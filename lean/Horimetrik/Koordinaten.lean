/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Codierung
import Horimetrik.Halbringe
import Horimetrik.Trilogie

/-!
# Coordinates, non-vacuity, and "exactly two computational worlds"

* `ℋ` in shape coordinates `(n, P)` and in value coordinates `(n, x)` is the same space
  (register S1 + S4); the value-side semiring (S11) therefore lives on `ℋ` itself.
* The fraction coordinate is Cantor's factorial fraction of the digits (register S28).
* Every carrying property is satisfiable on its own, so the impossibility theorems of
  `Seitentreue` and `Trilogie` are not vacuous.
* The classification of the book (Kap. 5, Anhang E/G): exactly the two side-pure
  arithmetics are law-abiding.
-/

namespace Horimetrik

/-- Value coordinates: `(n, P) ↦ (n, P(n+1))`. -/
def Hori.toV (h : Hori) : HoriV := ⟨h.n, h.val, h.val_lt⟩

/-- Shape coordinates and value coordinates describe the same space (register S1 + S4). -/
theorem Hori.toV_bijective : Function.Bijective Hori.toV := by
  constructor
  · intro a b hab
    have hn : a.n = b.n := congrArg HoriV.n hab
    have hv : a.val = b.val := congrArg HoriV.x hab
    obtain ⟨n, c, hc⟩ := a
    obtain ⟨m, c', hc'⟩ := b
    simp only at hn
    subst hn
    have := eq_of_ev_eq hc hc' hv
    subst this
    rfl
  · intro v
    obtain ⟨c, hc, hv⟩ := exists_encode v.valid
    exact ⟨⟨v.n, c, hc⟩, HoriV.ext rfl hv⟩

/-- The bijection `ℋ ≃ {(n, x) | x < (n+1)!}`. -/
noncomputable def Hori.equivV : Hori ≃ HoriV := Equiv.ofBijective _ Hori.toV_bijective

lemma Hori.equivV_apply (h : Hori) : Hori.equivV h = h.toV :=
  Equiv.ofBijective_apply _ _ h

lemma Hori.toV_equivV_symm (v : HoriV) : (Hori.equivV.symm v).toV = v := by
  rw [← Hori.equivV_apply]
  exact Equiv.apply_symm_apply _ v

lemma Hori.toV_injective : Function.Injective Hori.toV := Hori.toV_bijective.1

/-- The value-side addition (register S11) on `ℋ`. -/
noncomputable def Hori.vadd (a b : Hori) : Hori := Hori.equivV.symm (a.toV.add b.toV)

/-- The value-side multiplication (register S11) on `ℋ`. -/
noncomputable def Hori.vmul (a b : Hori) : Hori := Hori.equivV.symm (a.toV.mul b.toV)

/-- **Register S28:** the fraction coordinate `F = V_n/(n+1)!` is Cantor's factorial
fraction of the digits, `F(a) = ∑ a_i/(i+1)!` (book positions, here `i.val + 2`). -/
theorem Hori.frac_eq_digit_sum (n : ℕ) (a : H n) :
    (⟨n, P n a, (representable_iff n _).mp ⟨a, rfl⟩⟩ : Hori).frac =
      ∑ i : Fin n, ((a i : ℕ) : ℚ) / ((i.val + 2).factorial : ℚ) := by
  change ((ev (P n a) (n + 1) : ℕ) : ℚ) / ((n + 1).factorial : ℚ) = _
  rw [← V_eq_ev, V, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hdvd : (i.val + 2).factorial ∣ (n + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have hF : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hG : ((i.val + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [Nat.cast_mul, Nat.cast_div hdvd hG]
  field_simp

lemma Hori.vadd_toV (a b : Hori) : (Hori.vadd a b).toV = a.toV.add b.toV :=
  Hori.toV_equivV_symm _

lemma Hori.vmul_toV (a b : Hori) : (Hori.vmul a b).toV = a.toV.mul b.toV :=
  Hori.toV_equivV_symm _

theorem Hori.vadd_carried : ValueCarriedAdd Hori.vadd := fun a b =>
  congrArg HoriV.x (Hori.vadd_toV a b)

theorem Hori.vmul_carried : ValueCarriedMul Hori.vmul := fun a b =>
  congrArg HoriV.x (Hori.vmul_toV a b)

theorem Hori.vmul_comm (a b : Hori) : Hori.vmul a b = Hori.vmul b a := by
  unfold Hori.vmul
  rw [HoriV.mul_comm]

/-- A fraction-carried multiplication: horizon `n_a + n_b + 1`, value
`V(a) · V(b) · (n_a + n_b + 2)! / ((n_a+1)! (n_b+1)!)`. -/
private lemma fracBound (a b : Hori) :
    a.val * b.val *
        ((a.n + 1 + (b.n + 1)).factorial / ((a.n + 1).factorial * (b.n + 1).factorial))
      < (a.n + b.n + 1 + 1).factorial := by
  obtain ⟨q, hq⟩ := Nat.factorial_mul_factorial_dvd_factorial_add (a.n + 1) (b.n + 1)
  have hpos : 0 < (a.n + 1).factorial * (b.n + 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; exact absurd hq (Nat.factorial_pos _).ne'
    · exact h
  rw [show a.n + b.n + 1 + 1 = a.n + 1 + (b.n + 1) by omega, hq,
    Nat.mul_div_cancel_left _ hpos]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' a.val_lt b.val_lt) hqpos

private noncomputable def fMul (a b : Hori) : Hori :=
  Hori.equivV.symm ⟨a.n + b.n + 1, _, fracBound a b⟩

private theorem fMul_carried : FracCarriedMul fMul := by
  intro a b
  have hn : (fMul a b).n = a.n + b.n + 1 := congrArg HoriV.n (Hori.toV_equivV_symm _)
  have hv : (fMul a b).val = a.val * b.val *
      ((a.n + 1 + (b.n + 1)).factorial / ((a.n + 1).factorial * (b.n + 1).factorial)) :=
    congrArg HoriV.x (Hori.toV_equivV_symm _)
  unfold Hori.frac
  rw [hn, hv]
  obtain ⟨q, hq⟩ := Nat.factorial_mul_factorial_dvd_factorial_add (a.n + 1) (b.n + 1)
  have hpos : 0 < (a.n + 1).factorial * (b.n + 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [show a.n + b.n + 1 + 1 = a.n + 1 + (b.n + 1) by omega, hq,
    Nat.mul_div_cancel_left _ hpos]
  have ha : ((a.n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hb : ((b.n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hq0 : (q : ℚ) ≠ 0 := by
    intro h
    have : q = 0 := by exact_mod_cast h
    rw [this, mul_zero] at hq
    exact absurd hq (Nat.factorial_pos _).ne'
  push_cast
  field_simp

/-- **Non-vacuity:** each carrying property is satisfiable on its own (value-carried `⊗` even
commutatively), so the side-fidelity theorems are not vacuous — only distributivity makes the
mixed systems unsatisfiable. -/
theorem nonvacuous :
    (∃ add : Hori → Hori → Hori, ValueCarriedAdd add) ∧
    (∃ mul : Hori → Hori → Hori, ValueCarriedMul mul ∧ ∀ a b, mul a b = mul b a) ∧
    (∃ add : Hori → Hori → Hori, StructCarriedAdd add) ∧
    (∃ mul : Hori → Hori → Hori, StructCarriedMul mul) ∧
    (∃ mul : Hori → Hori → Hori, FracCarriedMul mul) :=
  ⟨⟨_, Hori.vadd_carried⟩, ⟨_, Hori.vmul_carried, Hori.vmul_comm⟩,
    ⟨Hori.boxplus, fun _ _ => rfl⟩, ⟨Hori.boxtimes, fun a b x => ev_mul a.c b.c x⟩,
    ⟨_, fMul_carried⟩⟩

/-- The semiring laws (without neutral elements) as they are used in the book. -/
def SemiringLaws (add mul : Hori → Hori → Hori) : Prop :=
  (∀ a b, add a b = add b a) ∧ (∀ a b c, add (add a b) c = add a (add b c)) ∧
  (∀ a b, mul a b = mul b a) ∧ (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
  LeftDistrib add mul ∧ RightDistrib add mul

/-- **"There are exactly two computational worlds"** (book Kap. 5, Anhang E and G):
the value world and the shape world each carry a law-abiding arithmetic, no mixture of
value, shape and fraction does, and the fraction carries no addition at all. -/
theorem exactly_two_worlds :
    (∃ add mul : Hori → Hori → Hori,
      ValueCarriedAdd add ∧ ValueCarriedMul mul ∧ SemiringLaws add mul) ∧
    (∃ add mul : Hori → Hori → Hori,
      StructCarriedAdd add ∧ StructCarriedMul mul ∧ SemiringLaws add mul) ∧
    (∀ add mul : Hori → Hori → Hori,
      ValueCarriedAdd add → StructCarriedMul mul → ¬ LeftDistrib add mul) ∧
    (∀ add mul : Hori → Hori → Hori, StructCarriedAdd add → ValueCarriedMul mul →
      ¬ (LeftDistrib add mul ∧ RightDistrib add mul)) ∧
    (¬ ∃ add : Hori → Hori → Hori, FracCarriedAdd add) ∧
    (∀ add mul : Hori → Hori → Hori,
      ValueCarriedAdd add → FracCarriedMul mul → ¬ LeftDistrib add mul) ∧
    (∀ add mul : Hori → Hori → Hori,
      StructCarriedAdd add → FracCarriedMul mul → ¬ LeftDistrib add mul) := by
  refine ⟨⟨Hori.vadd, Hori.vmul, Hori.vadd_carried, Hori.vmul_carried, ?_⟩,
    ⟨Hori.boxplus, Hori.boxtimes, fun _ _ => rfl, fun a b x => ev_mul a.c b.c x, ?_⟩,
    side_fidelity_A, side_fidelity_B_noncomm, not_exists_fracCarriedAdd,
    side_fidelity_value_frac, side_fidelity_struct_frac⟩
  · refine ⟨fun a b => Hori.toV_injective ?_, fun a b c => Hori.toV_injective ?_,
      Hori.vmul_comm, fun a b c => Hori.toV_injective ?_,
      fun a b c => Hori.toV_injective ?_, fun a b c => Hori.toV_injective ?_⟩
    · simp only [Hori.vadd_toV, HoriV.add_comm]
    · simp only [Hori.vadd_toV, HoriV.add_assoc]
    · simp only [Hori.vmul_toV, HoriV.mul_assoc]
    · simp only [Hori.vadd_toV, Hori.vmul_toV, HoriV.left_distrib]
    · simp only [Hori.vadd_toV, Hori.vmul_toV]
      rw [HoriV.mul_comm, HoriV.left_distrib, HoriV.mul_comm c.toV, HoriV.mul_comm c.toV]
  · refine ⟨Hori.boxplus_comm, Hori.boxplus_assoc, Hori.boxtimes_comm, Hori.boxtimes_assoc,
      Hori.left_distrib, fun a b c => ?_⟩
    rw [Hori.boxtimes_comm, Hori.left_distrib, Hori.boxtimes_comm c, Hori.boxtimes_comm c]

end Horimetrik
