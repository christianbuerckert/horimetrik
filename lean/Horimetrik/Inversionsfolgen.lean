/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Basic

/-!
# Inversion sequences (register S44, paper App. F, book Anhang J)

`H_n` is in bijection with the inversion sequences of length `n+1` (via
`e = (0, a_1, …, a_n)`) and hence with `S_{n+1}`; the structure horizon `σ(P_a)` is a
permutation statistic whose level sets have size `r · r!`.
-/

namespace Horimetrik

/-- Inversion sequences of length `N`: `(e_1, …, e_N)` with `0 ≤ e_j < j`. Index `j : Fin N`
is position `j.val + 1`, so `e j : Fin (j.val + 1)`. -/
abbrev InvSeq (N : ℕ) := (j : Fin N) → Fin (j.val + 1)

/-- `e = (0, a_1, …, a_n)`. -/
def toInvSeq (n : ℕ) (a : H n) : InvSeq (n + 1) :=
  Fin.cases (motive := fun j => Fin (j.val + 1)) 0 (fun i => a i)

/-- `H_n` is in bijection with the inversion sequences of length `n+1`. -/
theorem toInvSeq_bijective (n : ℕ) : Function.Bijective (toInvSeq n) := by
  refine ⟨fun a b h => funext fun i => ?_, fun e => ⟨fun i => e i.succ, funext fun j => ?_⟩⟩
  · exact congrFun h i.succ
  · induction j using Fin.cases with
    | zero => exact Subsingleton.elim (α := Fin 1) _ _
    | succ i => rfl

/-- The classical Lehmer code `e_j = |{i < j : π_i > π_j}|`. -/
def lehmer {N : ℕ} (π : Equiv.Perm (Fin N)) : InvSeq N := fun j =>
  ⟨((Finset.Iio j).filter fun i => π j < π i).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Fin.card_Iio j).le)⟩

/-- If `ρ` agrees with `π` at all positions after `j`, then the Lehmer entry `e_j(ρ)` counts
the values above `ρ j` among those not taken by `π` after position `j`. -/
private lemma lehmer_card_eq {N : ℕ} (π ρ : Equiv.Perm (Fin N)) (j : Fin N)
    (hρ : ∀ k, j < k → ρ k = π k) :
    ((Finset.Iio j).filter fun i => ρ j < ρ i).card =
      ((Finset.univ.filter fun v => ∀ k, j < k → π k ≠ v).filter fun v => ρ j < v).card := by
  refine Finset.card_nbij' ρ ρ.symm ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ,
      true_and] at hi ⊢
    refine ⟨fun k hk hki => ?_, hi.2⟩
    rw [← hρ k hk] at hki
    have := ρ.injective hki
    subst this
    exact absurd (hi.1.trans hk) (lt_irrefl _)
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ,
      true_and] at hv ⊢
    refine ⟨?_, by simpa using hv.2⟩
    rcases lt_trichotomy (ρ.symm v) j with h | h | h
    · exact h
    · exfalso
      have : ρ j = v := by rw [← h]; simp
      exact absurd hv.2 (by rw [this]; exact lt_irrefl _)
    · exfalso
      exact hv.1 _ h (by rw [← hρ _ h]; simp)
  · intro i _; simp
  · intro v _; simp

private lemma lehmer_injective (N : ℕ) : Function.Injective (lehmer (N := N)) := by
  classical
  intro π σ h
  by_contra hne
  have hex : ∃ j, π j ≠ σ j := by
    by_contra hall
    exact hne (Equiv.ext fun j => not_not.mp fun hj => hall ⟨j, hj⟩)
  set s := Finset.univ.filter fun j => π j ≠ σ j with hs_def
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, by simp [s, hj]⟩
  set j := s.max' hs with hj_def
  have hj : π j ≠ σ j := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hgt : ∀ k, j < k → σ k = π k := by
    intro k hk
    by_contra hk'
    have := s.le_max' k (by simp [s, Ne.symm hk'])
    exact absurd hk (not_lt.mpr this)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin N), T = Finset.univ.filter fun v => ∀ k, j < k → π k ≠ v :=
    ⟨_, rfl⟩
  have h1 := lehmer_card_eq π π j (fun _ _ => rfl)
  have h2 := lehmer_card_eq π σ j hgt
  rw [← hT] at h1 h2
  have hlj : ((Finset.Iio j).filter fun i => π j < π i).card =
      ((Finset.Iio j).filter fun i => σ j < σ i).card :=
    congrArg (fun e : InvSeq N => (e j : ℕ)) h
  have hπT : π j ∈ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hk hkj
    exact absurd (π.injective hkj) (ne_of_gt hk)
  have hσT : σ j ∈ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hk hkj
    rw [← hgt k hk] at hkj
    exact absurd (σ.injective hkj) (ne_of_gt hk)
  have key : ∀ x y : Fin N, x ∈ T → y ∈ T → x < y →
      (T.filter fun v => y < v).card < (T.filter fun v => x < v).card := by
    intro x y _ hy hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨y, by simp [hy, hxy], by simp⟩
    · intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, hxy.trans hv.2⟩
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · have := key _ _ hπT hσT hlt
    omega
  · have := key _ _ hσT hπT hlt
    omega

private lemma card_invSeq (N : ℕ) : Fintype.card (InvSeq N) = N.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) N, Finset.prod_range_add_one_eq_factorial]

/-- The Lehmer code is a bijection `S_N → InvSeq N`. -/
theorem lehmer_bijective (N : ℕ) : Function.Bijective (lehmer (N := N)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨lehmer_injective N, ?_⟩
  rw [card_invSeq, Fintype.card_perm, Fintype.card_fin]

/-! ### The structure horizon of `P_a` in terms of the digits -/

/-- The coefficient of `X^{\underline{n-1-i}}` in `P_a` is the digit `a_i` (0-based `i`). -/
private lemma P_apply_rev (n : ℕ) (a : H n) (i : Fin n) : P n a (n - 1 - i.val) = a i := by
  rw [P, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have := Fin.val_ne_of_ne hk
    simp only [Finsupp.single_apply, ite_eq_right_iff]
    omega
  · simp

/-- `P_a` has no coefficients at degrees `≥ n`. -/
private lemma P_apply_of_le (n : ℕ) (a : H n) {d : ℕ} (hd : n ≤ d) : P n a d = 0 := by
  rw [P, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Finsupp.single_apply, ite_eq_right_iff]
  omega

/-- `σ(P_a) ≤ r` iff every nonzero digit `a_i` (0-based `i`) satisfies `(n-1-i) + a_i ≤ r`. -/
private lemma sigma_P_le_iff (n r : ℕ) (a : H n) :
    sigma (P n a) ≤ r ↔ ∀ i : Fin n, (a i : ℕ) ≠ 0 → n - 1 - i.val + a i ≤ r := by
  rw [sigma_le_iff]
  constructor
  · intro h i hi
    have := h (n - 1 - i.val) (by rw [P_apply_rev]; exact hi)
    rwa [P_apply_rev] at this
  · intro h d hd
    by_cases hdn : d < n
    · have hdi : n - 1 - (⟨n - 1 - d, by omega⟩ : Fin n).val = d := by
        simp only
        omega
      rw [← hdi, P_apply_rev] at hd ⊢
      exact h _ hd
    · exact absurd (P_apply_of_le n a (by omega)) hd

/-- The admissible digits at position `i` for `σ(P_a) ≤ r` are `0, …, r - (n-1-i)`. -/
private lemma card_admissible (n r : ℕ) (hr : r ≤ n) (i : Fin n) :
    (Finset.univ.filter fun x : Fin (i.val + 2) => (x : ℕ) ≠ 0 → n - 1 - i.val + x ≤ r).card =
      r - (n - 1 - i.val) + 1 := by
  have hlt : r - (n - 1 - i.val) < i.val + 2 := by omega
  have : (Finset.univ.filter fun x : Fin (i.val + 2) => (x : ℕ) ≠ 0 → n - 1 - i.val + x ≤ r) =
      Finset.Iic ⟨r - (n - 1 - i.val), hlt⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    omega
  rw [this, Fin.card_Iic]

/-- `∏_{k<m} (r - k + 1) = (r+1)!` for `r ≤ m` (truncated subtraction). -/
private lemma prod_range_sub_add_one (m r : ℕ) (hr : r ≤ m) :
    ∏ k ∈ Finset.range m, (r - k + 1) = (r + 1).factorial := by
  induction m generalizing r with
  | zero =>
    obtain rfl : r = 0 := by omega
    simp
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Finset.prod_range_succ', Nat.factorial_succ (r + 1), ← ih r (by omega)]
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      ring

/-- The number of `a ∈ H_n` with `σ(P_a) ≤ r` is `(r+1)!` (for `r ≤ n`). -/
theorem card_sigma_le (n r : ℕ) (hr : r ≤ n) :
    (Finset.univ.filter fun a : H n => sigma (P n a) ≤ r).card = (r + 1).factorial := by
  have : (Finset.univ.filter fun a : H n => sigma (P n a) ≤ r) =
      Fintype.piFinset fun i : Fin n =>
        Finset.univ.filter fun x : Fin (i.val + 2) => (x : ℕ) ≠ 0 → n - 1 - i.val + x ≤ r := by
    ext a
    simp [Fintype.mem_piFinset, sigma_P_le_iff]
  rw [this, Fintype.card_piFinset]
  simp only [card_admissible n r hr]
  rw [Fin.prod_univ_eq_prod_range (fun i => r - (n - 1 - i) + 1) n,
    Finset.prod_range_reflect (fun k => r - k + 1) n, prod_range_sub_add_one n r hr]

/-- **Register S44** (level count): the number of `a ∈ H_n` with `σ(P_a) = r` is `r · r!`
for `1 ≤ r ≤ n`. -/
theorem card_sigma_eq (n r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ n) :
    (Finset.univ.filter fun a : H n => sigma (P n a) = r).card = r * r.factorial := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun a : H n => sigma (P n a) ≤ r) (fun a => sigma (P n a) ≤ r - 1)
  rw [Finset.filter_filter, Finset.filter_filter, card_sigma_le n r hr] at hsplit
  have e1 : (Finset.univ.filter fun a : H n => sigma (P n a) ≤ r ∧ sigma (P n a) ≤ r - 1) =
      Finset.univ.filter fun a : H n => sigma (P n a) ≤ r - 1 :=
    Finset.filter_congr fun a _ => by omega
  have e2 : (Finset.univ.filter fun a : H n => sigma (P n a) ≤ r ∧ ¬ sigma (P n a) ≤ r - 1) =
      Finset.univ.filter fun a : H n => sigma (P n a) = r :=
    Finset.filter_congr fun a _ => by omega
  rw [e1, e2, card_sigma_le n (r - 1) (by omega), Nat.sub_add_cancel h1] at hsplit
  rw [Nat.factorial_succ] at hsplit
  have : (r + 1) * r.factorial = r * r.factorial + r.factorial := by ring
  omega

/-- **Register S44** (σ as an inversion-sequence statistic): for `a ≠ 0`,
`σ(P_a) = n - min_{e_j > 0} ((j - 1) - e_j)` with `e = toInvSeq n a`, positions 1-based.
With 0-based `j` the quantity `(j-1) - e_j` reads `j.val - e_j`. -/
theorem sigma_eq_inv_stat (n : ℕ) (a : H n) (j₀ : Fin (n + 1)) (hj₀ : toInvSeq n a j₀ ≠ 0)
    (hmin : ∀ j, toInvSeq n a j ≠ 0 →
      j₀.val - (toInvSeq n a j₀ : ℕ) ≤ j.val - (toInvSeq n a j : ℕ)) :
    sigma (P n a) = n - (j₀.val - (toInvSeq n a j₀ : ℕ)) := by
  induction j₀ using Fin.cases with
  | zero => exact absurd (Subsingleton.elim (α := Fin 1) _ _) hj₀
  | succ i₀ =>
    have hi₀ : (a i₀ : ℕ) ≠ 0 := fun h => hj₀ (Fin.ext h)
    have ha₀ := (a i₀).isLt
    change sigma (P n a) = n - (i₀.val + 1 - a i₀)
    apply le_antisymm
    · rw [sigma_P_le_iff]
      intro i hi
      have := hmin i.succ (fun h => hi (congrArg Fin.val h))
      change i₀.val + 1 - (a i₀ : ℕ) ≤ i.val + 1 - (a i : ℕ) at this
      have := (a i).isLt
      omega
    · have := le_sigma (c := P n a) (d := n - 1 - i₀.val) (by rw [P_apply_rev]; exact hi₀)
      rw [P_apply_rev] at this
      omega

/-- The case `a = 0` of register S44: `σ(P_0) = 0`. -/
theorem sigma_P_zero (n : ℕ) : sigma (P n 0) = 0 :=
  Nat.le_zero.mp ((sigma_P_le_iff n 0 0).mpr fun _ hi => absurd rfl hi)

/-- The Lehmer code of the identity is `0`. -/
private lemma lehmer_one_val {N : ℕ} (j : Fin N) :
    (lehmer (1 : Equiv.Perm (Fin N)) j : ℕ) = 0 := by
  change ((Finset.Iio j).filter fun i =>
    (1 : Equiv.Perm (Fin N)) j < (1 : Equiv.Perm (Fin N)) i).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  simp only [Equiv.Perm.coe_one, id_eq]
  exact not_lt.mpr (Finset.mem_Iio.mp hi).le

/-- `toInvSeq` of the Lehmer code without its first entry is the Lehmer code. -/
private lemma toInvSeq_lehmer {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    toInvSeq n (fun i => lehmer π i.succ) j = lehmer π j := by
  induction j using Fin.cases with
  | zero => exact Subsingleton.elim (α := Fin 1) _ _
  | succ i => rfl

/-- **Register S44:** `σ` as a statistic on the permutations of `{0, …, n}`: `π ↦ σ(P_a)`, where
`a` is the Lehmer code of `π` without its first entry (which is always `0`). -/
noncomputable def permStat (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) : ℕ :=
  sigma (P n (fun i => lehmer π i.succ))

/-- The permutation statistic in terms of the Lehmer code `e = lehmer π`:
`σ = n - min_{e_j > 0} (j - e_j)` (0-based `j`). -/
theorem permStat_eq (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (j₀ : Fin (n + 1))
    (hj₀ : lehmer π j₀ ≠ 0)
    (hmin : ∀ j, lehmer π j ≠ 0 → j₀.val - (lehmer π j₀ : ℕ) ≤ j.val - (lehmer π j : ℕ)) :
    permStat n π = n - (j₀.val - (lehmer π j₀ : ℕ)) := by
  have h := sigma_eq_inv_stat n (fun i => lehmer π i.succ) j₀
    (by rw [toInvSeq_lehmer]; exact hj₀)
    (fun j hj => by
      rw [toInvSeq_lehmer, toInvSeq_lehmer]
      exact hmin j (by rwa [toInvSeq_lehmer] at hj))
  rw [toInvSeq_lehmer] at h
  exact h

/-- `permStat n π = 0` exactly for the identity (all Lehmer entries zero). -/
theorem permStat_eq_zero_iff (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    permStat n π = 0 ↔ π = 1 := by
  constructor
  · intro h
    have ha : ∀ i : Fin n, (lehmer π i.succ : ℕ) = 0 := by
      intro i
      by_contra hne
      have := (sigma_P_le_iff n 0 (fun i => lehmer π i.succ)).mp h.le i hne
      omega
    apply lehmer_injective
    funext j
    apply Fin.ext
    rw [lehmer_one_val]
    induction j using Fin.cases with
    | zero => exact Nat.lt_one_iff.mp (lehmer π 0).isLt
    | succ i => exact ha i
  · rintro rfl
    have h0 : (fun i : Fin n => lehmer (1 : Equiv.Perm (Fin (n + 1))) i.succ) = 0 :=
      funext fun i => Fin.ext (lehmer_one_val _)
    rw [permStat, h0, sigma_P_zero]

/-- **Register S44** on `S_{n+1}`: the level sets of the statistic have size `r · r!`. -/
theorem card_permStat_eq (n r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) => permStat n π = r).card =
      r * r.factorial := by
  rw [← card_sigma_eq n r h1 hr]
  refine Finset.card_bij (fun π _ => fun i : Fin n => lehmer π i.succ) ?_ ?_ ?_
  · intro π hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
  · intro π _ ρ _ h
    apply lehmer_injective
    funext j
    induction j using Fin.cases with
    | zero => exact Subsingleton.elim (α := Fin 1) _ _
    | succ i => exact congrFun h i
  · intro a ha
    obtain ⟨π, hπ⟩ := (lehmer_bijective (n + 1)).2 (toInvSeq n a)
    have hπa : (fun i : Fin n => lehmer π i.succ) = a := funext fun i => by rw [hπ]; rfl
    refine ⟨π, ?_, hπa⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [permStat, hπa]
    exact (Finset.mem_filter.mp ha).2

end Horimetrik
