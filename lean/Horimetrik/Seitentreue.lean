/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Basic

/-!
# The side-fidelity theorem (register S17, S18, S31)

An operation on `ℋ` is *value-carried* if the result value is the sum resp. product of
the operand values (the result horizon is free, as long as the result is valid), and
*structure-carried* if the result polynomial is the sum resp. product of the operand
polynomials (the result horizon is free, necessarily `≥ σ`). Paper §4, book Anhang E.

The theorems quantify over **all** operations `Hori → Hori → Hori` with the given
carrying property, i.e. over every choice of horizon rules ("selectors").
-/

namespace Horimetrik

/-- `⊕` is value-carried: `val(a ⊕ b) = val a + val b`. -/
def ValueCarriedAdd (add : Hori → Hori → Hori) : Prop :=
  ∀ a b, (add a b).val = a.val + b.val

/-- `⊗` is value-carried: `val(a ⊗ b) = val a · val b`. -/
def ValueCarriedMul (mul : Hori → Hori → Hori) : Prop :=
  ∀ a b, (mul a b).val = a.val * b.val

/-- `⊕` is structure-carried: `P_{a ⊕ b} = P_a + P_b`. -/
def StructCarriedAdd (add : Hori → Hori → Hori) : Prop :=
  ∀ a b, (add a b).c = a.c + b.c

/-- `⊗` is structure-carried: `P_{a ⊗ b} = P_a · P_b`. The product is stated pointwise on
`ℕ`; by `ev_injective` this determines the structure polynomial uniquely, so no product
formula for falling factorials needs to be fixed. -/
def StructCarriedMul (mul : Hori → Hori → Hori) : Prop :=
  ∀ a b x, ev (mul a b).c x = ev a.c x * ev b.c x

/-- Left distributivity `a ⊗ (b ⊕ c) = (a ⊗ b) ⊕ (a ⊗ c)`. -/
def LeftDistrib (add mul : Hori → Hori → Hori) : Prop :=
  ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Right distributivity `(a ⊕ b) ⊗ c = (a ⊗ c) ⊕ (b ⊗ c)`. -/
def RightDistrib (add mul : Hori → Hori → Hori) : Prop :=
  ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-! ### Auxiliary lemmas and elements for the proofs -/

/-- One term of the evaluation sum is bounded by the whole sum. -/
private lemma coeff_mul_le_ev (A : Struk) (d x : ℕ) : A d * x.descFactorial d ≤ ev A x := by
  by_cases hd : A d = 0
  · simp [hd]
  · unfold ev Finsupp.sum
    exact Finset.single_le_sum (f := fun d => A d * x.descFactorial d)
      (fun i _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hd)

/-- `x^{\underline d} ≥ x + 1 - d` for `d ≥ 1`. -/
private lemma sub_le_descFactorial {d : ℕ} (hd : d ≠ 0) (x : ℕ) :
    x + 1 - d ≤ x.descFactorial d :=
  (Nat.le_self_pow hd _).trans (Nat.pow_sub_le_descFactorial x d)

/-- **Constancy lemma.** A structure polynomial that takes the value `k` at arbitrarily
large arguments is the constant `k`. -/
private lemma eq_single_zero_of_unbounded {A : Struk} {k : ℕ}
    (h : ∀ M, ∃ T, M ≤ T ∧ ev A T = k) : A = Finsupp.single 0 k := by
  have hcoef : ∀ d, d ≠ 0 → A d = 0 := by
    intro d hd
    by_contra hA
    obtain ⟨T, hT, hev⟩ := h (k + d)
    have h1 := coeff_mul_le_ev A d T
    have h2 := sub_le_descFactorial hd T
    have h3 : T.descFactorial d ≤ A d * T.descFactorial d :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hA)
    omega
  have hA : A = Finsupp.single 0 (A 0) := by
    ext d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · simp [hcoef d hd.ne', hd.ne]
  obtain ⟨T, -, hev⟩ := h 0
  rw [hA] at hev ⊢
  simp only [ev_single, Nat.descFactorial_zero, mul_one] at hev
  rw [hev]

/-- `σ(k · P) ≥ k` for `P ≠ 0`: the digit bound forces large coefficients into large
horizons. -/
private lemma le_sigma_smul {c : Struk} (hc : c ≠ 0) (k : ℕ) : k ≤ sigma (k • c) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  obtain ⟨d, hd⟩ := Finsupp.ne_iff.mp hc
  have hd' : c d ≠ 0 := by simpa using hd
  have hkd : (k • c) d ≠ 0 := by simp [hd', hk.ne']
  have h1 := le_sigma hkd
  have h2 : k ≤ (k • c) d := by
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd')
  omega

/-- The constant `k` as an element of `ℋ`: horizon `k`, structure `k`. -/
private noncomputable def konst (k : ℕ) : Hori :=
  ⟨k, Finsupp.single 0 k, by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [sigma_single hk.ne']; simp⟩

@[simp] private lemma ev_konst (k x : ℕ) : ev (konst k).c x = k := by simp [konst]

@[simp] private lemma konst_val (k : ℕ) : (konst k).val = k := by simp [Hori.val]

/-- `g = (2, X)`: horizon 2, structure `X`, value 3. -/
private noncomputable def gX : Hori :=
  ⟨2, Finsupp.single 1 1, by rw [sigma_single one_ne_zero]; rfl⟩

private lemma gX_val : gX.val = 3 := by simp [Hori.val, gX]

/-- The chain `e_1 = u`, `e_{m+1} = e_m ⊕ u` (indexed from `0`: `chain add m = e_{m+1}`). -/
private noncomputable def chain (add : Hori → Hori → Hori) : ℕ → Hori
  | 0 => konst 1
  | m + 1 => add (chain add m) (konst 1)

private lemma chain_val_of_value {add : Hori → Hori → Hori} (hadd : ValueCarriedAdd add)
    (m : ℕ) : (chain add m).val = m + 1 := by
  induction m with
  | zero => simp [chain]
  | succ m ih => rw [chain, hadd, ih, konst_val]

private lemma mul_chain_val {add mul : Hori → Hori → Hori} (hadd : ValueCarriedAdd add)
    (hld : LeftDistrib add mul) (a : Hori) (m : ℕ) :
    (mul a (chain add m)).val = (m + 1) * (mul a (konst 1)).val := by
  induction m with
  | zero => simp [chain]
  | succ m ih => rw [chain, hld, hadd, ih]; ring

private lemma chain_c_of_struct {add : Hori → Hori → Hori} (hadd : StructCarriedAdd add)
    (m : ℕ) : (chain add m).c = (m + 1) • (konst 1).c := by
  induction m with
  | zero => simp [chain]
  | succ m ih => rw [chain, hadd, ih, succ_nsmul _ (m + 1)]

private lemma chain_val_of_struct {add : Hori → Hori → Hori} (hadd : StructCarriedAdd add)
    (m : ℕ) : (chain add m).val = m + 1 := by
  rw [Hori.val, chain_c_of_struct hadd, ev_smul, ev_konst, mul_one]

private lemma mul_chain_c_right {add mul : Hori → Hori → Hori} (hadd : StructCarriedAdd add)
    (hrd : RightDistrib add mul) (a : Hori) (m : ℕ) :
    (mul (chain add m) a).c = (m + 1) • (mul (konst 1) a).c := by
  induction m with
  | zero => simp [chain]
  | succ m ih => rw [chain, hrd, hadd, ih, succ_nsmul _ (m + 1)]

/-- Case (A), step 1: every `Q_m` is the constant `m`. -/
private lemma A_step1 {add mul : Hori → Hori → Hori} (hadd : ValueCarriedAdd add)
    (hmul : StructCarriedMul mul) (hld : LeftDistrib add mul) (m : ℕ) :
    (chain add m).c = Finsupp.single 0 (m + 1) := by
  have hQ : (chain add m).c ≠ 0 := by
    intro h0
    have := chain_val_of_value hadd m
    rw [Hori.val, h0, ev_zero] at this
    omega
  apply eq_single_zero_of_unbounded
  intro M
  have hpc : (mul (konst (M + 1)) (chain add m)).c = (M + 1) • (chain add m).c :=
    ev_injective fun x => by rw [hmul, ev_smul, ev_konst]
  have hpn : M + 1 ≤ (mul (konst (M + 1)) (chain add m)).n := by
    have := (mul (konst (M + 1)) (chain add m)).valid
    rw [hpc] at this
    exact (le_sigma_smul hQ (M + 1)).trans this
  refine ⟨(mul (konst (M + 1)) (chain add m)).n + 1, by omega, ?_⟩
  have h1 := mul_chain_val hadd hld (konst (M + 1)) m
  have h2 : (mul (konst (M + 1)) (konst 1)).val = M + 1 := by
    rw [Hori.val, hmul, ev_konst, ev_konst, mul_one]
  rw [h2, Hori.val, hpc, ev_smul] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos M) (h1.trans (Nat.mul_comm _ _))

/-- Case (B), via right distributivity: `P_{u ⊗ a}` is the constant `val a`. -/
private lemma B_right {add mul : Hori → Hori → Hori} (hadd : StructCarriedAdd add)
    (hmul : ValueCarriedMul mul) (hrd : RightDistrib add mul) (a : Hori) (ha : a.val ≠ 0) :
    (mul (konst 1) a).c = Finsupp.single 0 a.val := by
  have hA : (mul (konst 1) a).c ≠ 0 := by
    intro h0
    have := hmul (konst 1) a
    rw [Hori.val, h0, ev_zero, konst_val, one_mul] at this
    exact ha this.symm
  apply eq_single_zero_of_unbounded
  intro M
  have hpc := mul_chain_c_right hadd hrd a M
  have hpn : M + 1 ≤ (mul (chain add M) a).n := by
    have := (mul (chain add M) a).valid
    rw [hpc] at this
    exact (le_sigma_smul hA (M + 1)).trans this
  refine ⟨(mul (chain add M) a).n + 1, by omega, ?_⟩
  have h1 := hmul (chain add M) a
  rw [chain_val_of_struct hadd, Hori.val, hpc, ev_smul] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos M) h1

/-- Case (B), finale: if `P_{u ⊗ g} = 3`, then `u ⊗ (g ⊕ g)` has value `6` by left
distributivity but value `2(H+1) ≥ 8` by value-carried `⊗`. -/
private lemma B_finale {add mul : Hori → Hori → Hori} (hadd : StructCarriedAdd add)
    (hmul : ValueCarriedMul mul) (hld : LeftDistrib add mul)
    (h3 : (mul (konst 1) gX).c = Finsupp.single 0 3) : False := by
  have hc : (add gX gX).c = Finsupp.single 1 2 := by
    rw [hadd, gX, ← Finsupp.single_add]
  have hn : 3 ≤ (add gX gX).n := by
    have := (add gX gX).valid
    rw [hc, sigma_single two_ne_zero] at this
    exact this
  have e1 : (mul (konst 1) (add gX gX)).val = 2 * ((add gX gX).n + 1) := by
    rw [hmul, konst_val, one_mul, Hori.val, hc]; simp
  have e2 : (mul (konst 1) (add gX gX)).val = 6 := by
    rw [hld, Hori.val, hadd, h3, ← Finsupp.single_add]; simp
  omega

private lemma B_both {add mul : Hori → Hori → Hori} (hadd : StructCarriedAdd add)
    (hmul : ValueCarriedMul mul) (hld : LeftDistrib add mul) (hrd : RightDistrib add mul) :
    False := by
  have := B_right hadd hmul hrd gX (by rw [gX_val]; decide)
  rw [gX_val] at this
  exact B_finale hadd hmul hld this

/-- **Side fidelity, case (A)** (register S18, paper Thm. 4.1 (A)): if `⊕` is value-carried
and `⊗` structure-carried, left distributivity alone is unsatisfiable, for every choice of
horizon rules. -/
theorem side_fidelity_A (add mul : Hori → Hori → Hori)
    (hadd : ValueCarriedAdd add) (hmul : StructCarriedMul mul) :
    ¬ LeftDistrib add mul := by
  intro hld
  -- Step 2: `g ⊗ e_m` has structure `m X`, so its value `m (T+1)` outgrows `m r`.
  set r := (mul gX (konst 1)).val with hr
  have hpc : (mul gX (chain add r)).c = Finsupp.single 1 (r + 1) :=
    ev_injective fun x => by
      rw [hmul, A_step1 hadd hmul hld r]
      change ev (Finsupp.single 1 1) x * _ = _
      simp only [ev_single, Nat.descFactorial_one, Nat.descFactorial_zero]
      ring
  have hpn : r + 2 ≤ (mul gX (chain add r)).n := by
    have := (mul gX (chain add r)).valid
    rw [hpc, sigma_single (Nat.succ_ne_zero r)] at this
    omega
  have h1 := mul_chain_val hadd hld gX r
  rw [← hr, Hori.val, hpc, ev_single, Nat.descFactorial_one] at h1
  have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) h1
  omega

/-- **Side fidelity, case (B)** (register S18, paper Thm. 4.1 (B)): if `⊕` is
structure-carried and `⊗` value-carried, left distributivity and commutativity of `⊗` are
jointly unsatisfiable. -/
theorem side_fidelity_B (add mul : Hori → Hori → Hori)
    (hadd : StructCarriedAdd add) (hmul : ValueCarriedMul mul)
    (hcomm : ∀ a b, mul a b = mul b a) :
    ¬ LeftDistrib add mul := by
  intro hld
  refine B_both hadd hmul hld fun a b c => ?_
  rw [hcomm (add a b) c, hld, hcomm c a, hcomm c b]

/-- **Side fidelity, noncommutative case (B)** (register S31, paper App. C): structure-carried
`⊕` and value-carried `⊗` cannot satisfy both distributive laws — without commutativity,
associativity, or neutral elements. -/
theorem side_fidelity_B_noncomm (add mul : Hori → Hori → Hori)
    (hadd : StructCarriedAdd add) (hmul : ValueCarriedMul mul) :
    ¬ (LeftDistrib add mul ∧ RightDistrib add mul) := fun ⟨hld, hrd⟩ =>
  B_both hadd hmul hld hrd

end Horimetrik
