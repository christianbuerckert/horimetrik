/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Basic

/-!
# The side-fidelity theorem (register S18, S31, S46)

An operation on `ℋ` is *value-carried* if the result value is the sum resp. product of
the operand values (the result horizon is free, as long as the result is valid), and
*structure-carried* if the result polynomial is the sum resp. product of the operand
polynomials (the result horizon is free, necessarily `≥ σ`). Paper §4, book Anhang E.

The theorems quantify over **all** operations `Hori → Hori → Hori` with the given
carrying property, i.e. over every choice of horizon rules ("selectors").

The constancy steps use the one-point principle `const_of_one_point` (register S45)
instead of driving horizons to infinity. Case (B) therefore needs only finitely many
instances of the laws (register S46): `side_fidelity_B_three_instances`,
`side_fidelity_B_pair`.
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

/-! ### Case (A): value-carried `⊕`, structure-carried `⊗` -/

/-- The constant `k` as an element of `ℋ`: horizon `k`, structure `k`. -/
private noncomputable def konst (k : ℕ) : Hori :=
  ⟨k, Finsupp.single 0 k, by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [sigma_single hk.ne']; simp⟩

@[simp] private lemma ev_konst (k x : ℕ) : ev (konst k).c x = k := by simp [konst]

/-- The chain `e_1 = u`, `e_{m+1} = e_m ⊕ u` (indexed from `0`: `chain add m = e_{m+1}`). -/
private noncomputable def chain (add : Hori → Hori → Hori) : ℕ → Hori
  | 0 => Hori.u
  | m + 1 => add (chain add m) Hori.u

/-- Left distributivity and value-carried `⊕`: `val(a ⊗ e_{m+1}) = (m+1) · val(a ⊗ u)`. -/
private lemma mul_chain_val {add mul : Hori → Hori → Hori} (hadd : ValueCarriedAdd add)
    (hld : LeftDistrib add mul) (a : Hori) (m : ℕ) :
    (mul a (chain add m)).val = (m + 1) * (mul a Hori.u).val := by
  induction m with
  | zero => simp [chain]
  | succ m ih => rw [chain, hld, hadd, ih]; ring

/-- Case (A), step 1: `e_{m+1}` has structure `m + 1`. One point suffices: the multiplier
`a = (m+1, m+1)` gives `P_{a ⊗ e} = (m+1) · P_e` and `val(a ⊗ e) = (m+1)²`. -/
private lemma A_step1 {add mul : Hori → Hori → Hori} (hadd : ValueCarriedAdd add)
    (hmul : StructCarriedMul mul) (hld : LeftDistrib add mul) (m : ℕ) :
    (chain add m).c = Finsupp.single 0 (m + 1) := by
  have hpc : (mul (konst (m + 1)) (chain add m)).c = (m + 1) • (chain add m).c :=
    ev_injective fun x => by rw [hmul, ev_smul, ev_konst]
  have hvalid := (mul (konst (m + 1)) (chain add m)).valid
  rw [hpc] at hvalid
  have h1 := mul_chain_val hadd hld (konst (m + 1)) m
  rw [Hori.val, Hori.val, hpc, ev_smul, hmul, ev_konst] at h1
  simp only [Hori.u_c, ev_single, Nat.descFactorial_zero, mul_one] at h1
  exact const_of_one_point (Nat.succ_ne_zero m) hvalid
    (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h1)

/-- **Side fidelity, case (A)** (register S18, paper Thm. 4.1 (A)): if `⊕` is value-carried
and `⊗` structure-carried, left distributivity alone is unsatisfiable, for every choice of
horizon rules. -/
theorem side_fidelity_A (add mul : Hori → Hori → Hori)
    (hadd : ValueCarriedAdd add) (hmul : StructCarriedMul mul) :
    ¬ LeftDistrib add mul := by
  intro hld
  -- Step 2: `g ⊗ e_m` has structure `m X`, so its value `m (T+1)` outgrows `m r`.
  set r := (mul Hori.g Hori.u).val with hr
  have hpc : (mul Hori.g (chain add r)).c = Finsupp.single 1 (r + 1) :=
    ev_injective fun x => by
      rw [hmul, A_step1 hadd hmul hld r, Hori.g_c]
      simp only [ev_single, Nat.descFactorial_one, Nat.descFactorial_zero]
      ring
  have hpn : r + 2 ≤ (mul Hori.g (chain add r)).n := by
    have := (mul Hori.g (chain add r)).valid
    rw [hpc, sigma_single (Nat.succ_ne_zero r)] at this
    omega
  have h1 := mul_chain_val hadd hld Hori.g r
  rw [← hr, Hori.val, hpc, ev_single, Nat.descFactorial_one] at h1
  have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) h1
  omega

/-! ### Case (B): structure-carried `⊕`, value-carried `⊗` -/

/-- `f_3 = (u ⊕ u) ⊕ u` has value 3. -/
private lemma f3_val {add : Hori → Hori → Hori} (hadd : StructCarriedAdd add) :
    (add (add Hori.u Hori.u) Hori.u).val = 3 := by
  rw [Hori.val, hadd, hadd]; simp [ev_add]

/-- A value-carried product of value 9 with structure `3 · A`: the one-point principle
forces `A = 3`. -/
private lemma B_one_point {mul : Hori → Hori → Hori} (hmul : ValueCarriedMul mul)
    {a b : Hori} {A : Struk} (hab : a.val * b.val = 9) (hc : (mul a b).c = 3 • A) :
    A = Finsupp.single 0 3 := by
  have hval := hmul a b
  rw [hab, Hori.val, hc, ev_smul] at hval
  have hvalid := (mul a b).valid
  rw [hc] at hvalid
  exact const_of_one_point (by decide) hvalid (by omega)

/-- Case (B), finale: if `P_{u ⊗ g} = 3`, then `u ⊗ (g ⊕ g)` has value `6` by the left
distributive instance but value `2(H+1) ≥ 8` by value-carried `⊗`. -/
private lemma B_finale {add mul : Hori → Hori → Hori} (hadd : StructCarriedAdd add)
    (hmul : ValueCarriedMul mul)
    (l1 : mul Hori.u (add Hori.g Hori.g) = add (mul Hori.u Hori.g) (mul Hori.u Hori.g))
    (h3 : (mul Hori.u Hori.g).c = Finsupp.single 0 3) : False := by
  have hc : (add Hori.g Hori.g).c = Finsupp.single 1 2 := by
    rw [hadd, Hori.g_c, ← Finsupp.single_add]
  have hn : 3 ≤ (add Hori.g Hori.g).n := by
    have := (add Hori.g Hori.g).valid
    rwa [hc, sigma_single two_ne_zero] at this
  have e1 : (mul Hori.u (add Hori.g Hori.g)).val = 2 * ((add Hori.g Hori.g).n + 1) := by
    rw [hmul, Hori.u_val, one_mul, Hori.val, hc]; simp
  have e2 : (mul Hori.u (add Hori.g Hori.g)).val = 6 := by
    rw [l1, Hori.val, hadd, h3, ← Finsupp.single_add]; simp
  omega

/-- **Two instances suffice for case (B)** (register S46): one left and one right instance,
`u ⊗ (g ⊕ g) = (u ⊗ g) ⊕ (u ⊗ g) = (u ⊕ u) ⊗ g`. The left side has value `2(N+1) ≥ 8`
(`g ⊕ g` has shape `2X`, horizon `N ≥ 3`), the right side value `2 · 3`. No one-point
principle needed. -/
theorem side_fidelity_B_two_instances (add mul : Hori → Hori → Hori)
    (hadd : StructCarriedAdd add) (hmul : ValueCarriedMul mul) :
    ¬ (mul Hori.u (add Hori.g Hori.g) = add (mul Hori.u Hori.g) (mul Hori.u Hori.g) ∧
       mul (add Hori.u Hori.u) Hori.g = add (mul Hori.u Hori.g) (mul Hori.u Hori.g)) := by
  rintro ⟨l, r⟩
  have hc : (add Hori.g Hori.g).c = Finsupp.single 1 2 := by
    rw [hadd, Hori.g_c, ← Finsupp.single_add]
  have hn : 3 ≤ (add Hori.g Hori.g).n := by
    have := (add Hori.g Hori.g).valid
    rwa [hc, sigma_single two_ne_zero] at this
  have e1 : (mul Hori.u (add Hori.g Hori.g)).val = 2 * ((add Hori.g Hori.g).n + 1) := by
    rw [hmul, Hori.u_val, one_mul, Hori.val, hc]; simp
  have hu : (add Hori.u Hori.u).val = 2 := by
    rw [Hori.val, hadd]; simp [ev_add]
  have e2 : (mul Hori.u (add Hori.g Hori.g)).val = 6 := by
    rw [l, ← r, hmul, hu, Hori.g_val]
  omega

/-- **Finite witnesses for case (B)** (register S46): three instances of distributivity —
two right, one left — already contradict structure-carried `⊕` with value-carried `⊗`. -/
theorem side_fidelity_B_three_instances (add mul : Hori → Hori → Hori)
    (hadd : StructCarriedAdd add) (hmul : ValueCarriedMul mul) :
    ¬ (mul (add Hori.u Hori.u) Hori.g = add (mul Hori.u Hori.g) (mul Hori.u Hori.g) ∧
       mul (add (add Hori.u Hori.u) Hori.u) Hori.g =
         add (mul (add Hori.u Hori.u) Hori.g) (mul Hori.u Hori.g) ∧
       mul Hori.u (add Hori.g Hori.g) = add (mul Hori.u Hori.g) (mul Hori.u Hori.g)) := by
  rintro ⟨r1, r2, l1⟩
  -- `P_{f_3 ⊗ g} = 3 · P_{u ⊗ g}` by the two right instances
  have hc : (mul (add (add Hori.u Hori.u) Hori.u) Hori.g).c = 3 • (mul Hori.u Hori.g).c := by
    rw [r2, hadd, r1, hadd]; simp [succ_nsmul]
  exact B_finale hadd hmul l1
    (B_one_point hmul (by rw [f3_val hadd, Hori.g_val]) hc)

/-- **Side fidelity, case (B), sharpened** (register S18): left distributivity together with
commutativity of the single pair `(u, g)` is already unsatisfiable. -/
theorem side_fidelity_B_pair (add mul : Hori → Hori → Hori)
    (hadd : StructCarriedAdd add) (hmul : ValueCarriedMul mul)
    (hug : mul Hori.u Hori.g = mul Hori.g Hori.u) :
    ¬ LeftDistrib add mul := by
  intro hld
  -- `P_{g ⊗ f_3} = 3 · P_{g ⊗ u}` by two left instances
  have hc : (mul Hori.g (add (add Hori.u Hori.u) Hori.u)).c = 3 • (mul Hori.g Hori.u).c := by
    rw [hld, hadd, hld, hadd]; simp [succ_nsmul]
  have h3 := B_one_point hmul (by rw [Hori.g_val, f3_val hadd]) hc
  exact B_finale hadd hmul (hld _ _ _) (hug ▸ h3)

/-- **Side fidelity, case (B)** (register S18, paper Thm. 4.1 (B)): if `⊕` is
structure-carried and `⊗` value-carried, left distributivity and commutativity of `⊗` are
jointly unsatisfiable. -/
theorem side_fidelity_B (add mul : Hori → Hori → Hori)
    (hadd : StructCarriedAdd add) (hmul : ValueCarriedMul mul)
    (hcomm : ∀ a b, mul a b = mul b a) :
    ¬ LeftDistrib add mul :=
  side_fidelity_B_pair add mul hadd hmul (hcomm _ _)

/-- **Side fidelity, noncommutative case (B)** (register S31, paper App. C): structure-carried
`⊕` and value-carried `⊗` cannot satisfy both distributive laws — without commutativity,
associativity, or neutral elements. -/
theorem side_fidelity_B_noncomm (add mul : Hori → Hori → Hori)
    (hadd : StructCarriedAdd add) (hmul : ValueCarriedMul mul) :
    ¬ (LeftDistrib add mul ∧ RightDistrib add mul) := fun ⟨hld, hrd⟩ =>
  side_fidelity_B_two_instances add mul hadd hmul ⟨hld _ _ _, hrd _ _ _⟩

end Horimetrik
