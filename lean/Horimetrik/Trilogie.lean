/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Seitentreue

/-!
# Three-sided side fidelity: the fraction identity (register S28, S29, S30)

Besides value and shape, every Hori number has a third identity, its *fraction*
`F(a) = ∑ a_i/(i+1)! = V_n(a)/(n+1)! ∈ [0, 1)` (Cantor's factorial fractions,
register S28). The fraction carries no arithmetic of its own and cannot be interwoven with
either side (paper App. C, book Anhang G.4/G.5).

For S30 a single instance of left distributivity suffices (register S46,
`side_fidelity_struct_frac_one_instance`); the decision at one point is the uniqueness of
the Hori representation, as in the one-point principle (register S45).
-/

namespace Horimetrik

/-- The fraction coordinate `F = V_n / (n+1)!` (register S28). -/
def Hori.frac (h : Hori) : ℚ := (h.val : ℚ) / ((h.n + 1).factorial : ℚ)

/-- `⊕` is fraction-carried: `F(a ⊕ b) = F(a) + F(b)`. -/
def FracCarriedAdd (add : Hori → Hori → Hori) : Prop :=
  ∀ a b, (add a b).frac = a.frac + b.frac

/-- `⊗` is fraction-carried: `F(a ⊗ b) = F(a) · F(b)`. -/
def FracCarriedMul (mul : Hori → Hori → Hori) : Prop :=
  ∀ a b, (mul a b).frac = a.frac * b.frac

/-! ### Helpers -/

/-- Every fraction lies in `[0, 1)`: `F(h) < 1` (from `val h < (n+1)!`). -/
lemma Hori.frac_lt_one (h : Hori) : h.frac < 1 := by
  unfold Hori.frac
  have hpos : (0 : ℚ) < ((h.n + 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_lt_one hpos]
  exact_mod_cast h.val_lt

/-- A fraction-carried product, cleared of denominators:
`F(c) = F(a) · F(b)` iff `V(c) · (n_a+1)! · (n_b+1)! = V(a) · V(b) · (n_c+1)!`. -/
lemma Hori.val_mul_factorial_of_frac_eq {a b c : Hori} (h : c.frac = a.frac * b.frac) :
    c.val * ((a.n + 1).factorial * (b.n + 1).factorial) =
      a.val * b.val * (c.n + 1).factorial := by
  unfold Hori.frac at h
  have ha : ((a.n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hb : ((b.n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc : ((c.n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [div_mul_div_comm, div_eq_div_iff hc (mul_ne_zero ha hb)] at h
  exact_mod_cast h

/-- `F(u) = 1/2`. -/
private lemma u_frac : Hori.u.frac = 1 / 2 := by
  rw [Hori.frac, Hori.u_val, Hori.u_n]
  norm_num [Nat.factorial]

/-- The chain `e_1 = u`, `e_{m+1} = e_m ⊕ u` (indexed from `0`: `trChain add m = e_{m+1}`). -/
private noncomputable def trChain (add : Hori → Hori → Hori) : ℕ → Hori
  | 0 => Hori.u
  | m + 1 => add (trChain add m) Hori.u

/-- **Register S29, part 1:** there is no fraction-carried addition on `ℋ`
(`F(u) + F(u) = 1/2 + 1/2 = 1`, but every fraction is `< 1`). -/
theorem not_exists_fracCarriedAdd : ¬ ∃ add : Hori → Hori → Hori, FracCarriedAdd add := by
  rintro ⟨add, hadd⟩
  have h := (add Hori.u Hori.u).frac_lt_one
  rw [hadd, u_frac] at h
  norm_num at h

/-- **Register S29, part 2:** value-carried `⊕` with fraction-carried `⊗` violates left
distributivity, for every choice of horizon rules. -/
theorem side_fidelity_value_frac (add mul : Hori → Hori → Hori)
    (hadd : ValueCarriedAdd add) (hmul : FracCarriedMul mul) :
    ¬ LeftDistrib add mul := by
  intro hld
  -- `val e_m = m`
  have he_val : ∀ m, (trChain add m).val = m + 1 := by
    intro m
    induction m with
    | zero => exact Hori.u_val
    | succ m ih => rw [trChain, hadd, ih, Hori.u_val]
  obtain ⟨w, hw⟩ : ∃ w, (mul Hori.u Hori.u).val = w := ⟨_, rfl⟩
  -- left distributivity + value-carried `⊕`: `val(u ⊗ e_m) = m · w`
  have hmul_val : ∀ m, (mul Hori.u (trChain add m)).val = (m + 1) * w := by
    intro m
    induction m with
    | zero => rw [trChain, hw]; ring
    | succ m ih => rw [trChain, hld, hadd, ih, hw]; ring
  -- `w ≥ 1`, since `F(u ⊗ u) = 1/4 ≠ 0`
  have hw_pos : 0 < w := by
    have h := Hori.val_mul_factorial_of_frac_eq (hmul Hori.u Hori.u)
    rw [Hori.u_val, hw] at h
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0] at h
      have := Nat.factorial_pos ((mul Hori.u Hori.u).n + 1)
      omega
    · exact h0
  -- fraction-carried `⊗`: `(h_m+1)! = 2w · (N_m+1)!`
  have key : ∀ m, 2 * w * ((trChain add m).n + 1).factorial =
      ((mul Hori.u (trChain add m)).n + 1).factorial := by
    intro m
    have h := Hori.val_mul_factorial_of_frac_eq (hmul Hori.u (trChain add m))
    rw [hmul_val, Hori.u_val, he_val, Hori.u_n] at h
    have h2 : (1 + 1).factorial = 2 := rfl
    rw [h2] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
    linarith
  -- choose `m = (2w)!`: then `(2w)! < (N_m+1)!`, so `2w ≤ N_m`
  have hfpos := Nat.factorial_pos (2 * w)
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = (2 * w).factorial := ⟨(2 * w).factorial - 1, by omega⟩
  have hlt := (trChain add m).val_lt
  rw [he_val, hm] at hlt
  have hN : 2 * w < (trChain add m).n + 1 := by
    by_contra hc
    exact absurd (Nat.factorial_le (not_lt.mp hc)) (not_le.mpr hlt)
  have hk := key m
  have hpos := Nat.factorial_pos ((trChain add m).n + 1)
  by_cases hh : (mul Hori.u (trChain add m)).n ≤ (trChain add m).n
  · -- `(h+1)! ≤ (N+1)! < 2w · (N+1)!`
    have := Nat.factorial_le (Nat.succ_le_succ hh)
    nlinarith
  · -- `h ≥ N + 1`, so `(N+2) · (N+1)! ≤ (h+1)! = 2w · (N+1)!`, i.e. `N + 2 ≤ 2w`
    rw [not_le] at hh
    have h3 := Nat.factorial_le
      (show (trChain add m).n + 1 + 1 ≤ (mul Hori.u (trChain add m)).n + 1 by omega)
    rw [Nat.factorial_succ ((trChain add m).n + 1), ← hk] at h3
    have : (trChain add m).n + 1 + 1 ≤ 2 * w := Nat.le_of_mul_le_mul_right h3 hpos
    omega

/-- **Finite witness for S30** (register S46): the single instance
`u ⊗ (u ⊕ u) = (u ⊗ u) ⊕ (u ⊗ u)` of left distributivity already fails. -/
theorem side_fidelity_struct_frac_one_instance (add mul : Hori → Hori → Hori)
    (hadd : StructCarriedAdd add) (hmul : FracCarriedMul mul) :
    mul Hori.u (add Hori.u Hori.u) ≠ add (mul Hori.u Hori.u) (mul Hori.u Hori.u) := by
  intro hinst
  -- `f = u ⊕ u` has structure `2`, horizon `N ≥ σ = 2`, value `2`
  have hfc : (add Hori.u Hori.u).c = Finsupp.single 0 2 := by
    rw [hadd, Hori.u_c, ← Finsupp.single_add]
  have hN : 2 ≤ (add Hori.u Hori.u).n := by
    have := (add Hori.u Hori.u).valid
    rwa [hfc, sigma_single two_ne_zero] at this
  have hfval : (add Hori.u Hori.u).val = 2 := by simp [Hori.val, hfc]
  -- the instance + structure-carried `⊕`: `P_{u ⊗ f} = 2 · A`, `A = P_{u ⊗ u}`
  have hgc :
      (mul Hori.u (add Hori.u Hori.u)).c = (mul Hori.u Hori.u).c + (mul Hori.u Hori.u).c := by
    rw [hinst, hadd]
  have hvalid := (mul Hori.u (add Hori.u Hori.u)).valid
  rw [hgc] at hvalid
  have hgv : (mul Hori.u (add Hori.u Hori.u)).val =
      2 * ev (mul Hori.u Hori.u).c ((mul Hori.u (add Hori.u Hori.u)).n + 1) := by
    rw [Hori.val, hgc, ev_add]; ring
  have h := Hori.val_mul_factorial_of_frac_eq (hmul Hori.u (add Hori.u Hori.u))
  rw [Hori.u_val, Hori.u_n, hfval, hgv] at h
  generalize (mul Hori.u (add Hori.u Hori.u)).n = T at h hvalid
  generalize (add Hori.u Hori.u).n = N at h hN
  generalize (mul Hori.u Hori.u).c = A at h hvalid
  -- fraction-carried `⊗`: `2 · A(T+1) · (N+1)! = (T+1)!`
  have h2 : (1 + 1).factorial = 2 := rfl
  rw [h2] at h
  have key : 2 * ev A (T + 1) * (N + 1).factorial = (T + 1).factorial := by linarith
  have hposT := Nat.factorial_pos (T + 1)
  by_cases hTN : T ≤ N
  · -- `T ≤ N` would force `2 · A(T+1) = 1`
    have h1 := Nat.factorial_le (Nat.succ_le_succ hTN)
    rcases Nat.eq_zero_or_pos (ev A (T + 1)) with h0 | h0
    · rw [h0] at key
      omega
    · nlinarith
  · -- `T = N + k`, `k ≥ 1`: `2 · A(T+1) = (T+1)^{\underline k} = ev (X^{\underline k}) (T+1)`
    rw [not_le] at hTN
    obtain ⟨k, hk⟩ : ∃ k, T = N + k := ⟨T - N, by omega⟩
    have hdesc : (N + 1).factorial * (T + 1).descFactorial k = (T + 1).factorial := by
      have := Nat.factorial_mul_descFactorial (show k ≤ T + 1 by omega)
      rwa [show T + 1 - k = N + 1 by omega] at this
    have hv : 2 * ev A (T + 1) = (T + 1).descFactorial k := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (N + 1))
      rw [hdesc, ← key]; ring
    -- both `2 · A` and `X^{\underline k}` are representable in `H_T` (σ = k + 1 ≤ T)
    have hsig : sigma (Finsupp.single k 1) ≤ T := by
      rw [sigma_single one_ne_zero]; omega
    have heq : A + A = Finsupp.single k 1 :=
      eq_of_ev_eq hvalid hsig (by rw [ev_add, ev_single]; omega)
    -- coefficient at `k`: `2 · A_k = 1` in `ℕ`
    have := congrArg (· k) heq
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
    omega

/-- **Register S30 (trilogy keystone):** structure-carried `⊕` with fraction-carried `⊗`
violates left distributivity, for every choice of horizon rules. -/
theorem side_fidelity_struct_frac (add mul : Hori → Hori → Hori)
    (hadd : StructCarriedAdd add) (hmul : FracCarriedMul mul) :
    ¬ LeftDistrib add mul := fun hld =>
  side_fidelity_struct_frac_one_instance add mul hadd hmul (hld _ _ _)

end Horimetrik
