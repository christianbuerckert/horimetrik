/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Basic

/-!
# Finite horizons and the encoding (register D1, D2, S1, S2, S4)

`H_n = {(a_1, …, a_n) | 0 ≤ a_i ≤ i}` with the value map
`V_n(a) = ∑ a_i · (n+1)!/(i+1)!` (spec, Definitions 1.1 and 1.2).

In Lean, position `i` (1-based in the book) is the index `i : Fin n` with `i.val = i - 1`,
and the digit bound `a_i ≤ i` becomes `a i : Fin (i.val + 2)`.
-/

namespace Horimetrik

/-! ### Helper lemmas -/

/-- Evaluation is additive over finite sums. -/
lemma ev_sum {ι : Type*} (s : Finset ι) (f : ι → Struk) (x : ℕ) :
    ev (∑ i ∈ s, f i) x = ∑ i ∈ s, ev (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ev_add, ih]

/-- The coefficients of `P_a`: position `d < n` carries the digit `a_{n-d}`, all other
positions carry `0`. -/
lemma P_apply (n : ℕ) (a : H n) (d : ℕ) :
    P n a d = if h : d < n then (a ⟨n - 1 - d, by omega⟩ : ℕ) else 0 := by
  unfold P
  rw [Finsupp.finsetSum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n - 1 - d, by omega⟩]
    · rw [Finsupp.single_apply, ite_eq_left (by simp only; omega)]
    · intro j _ hj
      have := j.isLt
      rw [Finsupp.single_apply, ite_eq_right]
      intro hjd
      apply hj
      ext
      simp only
      omega
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have := j.isLt
    rw [Finsupp.single_apply, ite_eq_right]
    omega

/-- The digit at index `i` is the coefficient of `X^{\underline{n-1-i}}` in `P_a`. -/
lemma P_apply_index (n : ℕ) (a : H n) (i : Fin n) : P n a (n - 1 - i.val) = a i := by
  unfold P
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have := i.isLt
    have := j.isLt
    rw [Finsupp.single_apply, ite_eq_right]
    intro h
    apply hj
    ext
    omega
  · simp

/-- `P_a` is representable in `H_n`. -/
lemma sigma_P_le (n : ℕ) (a : H n) : sigma (P n a) ≤ n := by
  rw [sigma_le_iff]
  intro d hd
  rw [P_apply] at hd ⊢
  split_ifs at hd ⊢ with h
  · have : (a ⟨n - 1 - d, by omega⟩ : ℕ) < n - 1 - d + 2 := (a _).isLt
    omega
  · exact absurd rfl hd

/-- The evaluation theorem, stated before its use in `V_bijective`. -/
lemma V_eq_ev_aux (n : ℕ) (a : H n) : V n a = ev (P n a) (n + 1) := by
  unfold V P
  rw [ev_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [ev_single, Nat.descFactorial_eq_div (by omega),
    show n + 1 - (n - 1 - i.val) = i.val + 2 by omega]

/-! ### Main results -/

/-- `|H_n| = (n+1)!` (spec Def. 1.1). -/
theorem card_H (n : ℕ) : Fintype.card (H n) = (n + 1).factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 2) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n + 1)]
    ring

/-- Values lie in `[0, (n+1)!)`. -/
theorem V_lt (n : ℕ) (a : H n) : V n a < (n + 1).factorial := by
  rw [V_eq_ev_aux]
  exact ev_lt_of_sigma_le (sigma_P_le n a)

/-- **Register S1** (spec Satz 1.3): `V_n : H_n → {0, …, (n+1)! - 1}` is bijective. -/
theorem V_bijective (n : ℕ) :
    Function.Bijective (fun a : H n => (⟨V n a, V_lt n a⟩ : Fin (n + 1).factorial)) := by
  have hinj : Function.Injective
      (fun a : H n => (⟨V n a, V_lt n a⟩ : Fin (n + 1).factorial)) := by
    intro a b hab
    have h : V n a = V n b := congrArg Fin.val hab
    rw [V_eq_ev_aux, V_eq_ev_aux] at h
    have hP := eq_of_ev_eq (sigma_P_le n a) (sigma_P_le n b) h
    funext i
    apply Fin.ext
    rw [← P_apply_index n a i, ← P_apply_index n b i, hP]
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [card_H, Fintype.card_fin]⟩

/-- **Register S2**, evaluation theorem (spec Satz 2.3): `V_n(a) = P_a(n+1)`. -/
theorem V_eq_ev (n : ℕ) (a : H n) : V n a = ev (P n a) (n + 1) := by
  exact V_eq_ev_aux n a

/-- **Register S4**, representability criterion (spec Satz 4.2): a structure polynomial
is the structure polynomial of some `a ∈ H_n` iff `σ(P) ≤ n`. -/
theorem representable_iff (n : ℕ) (c : Struk) : (∃ a : H n, P n a = c) ↔ sigma c ≤ n := by
  constructor
  · rintro ⟨a, rfl⟩
    exact sigma_P_le n a
  · intro hc
    have hbound : ∀ i : Fin n, c (n - 1 - i.val) < i.val + 2 := by
      intro i
      have hi := i.isLt
      by_cases h0 : c (n - 1 - i.val) = 0
      · omega
      · have := sigma_le_iff.mp hc _ h0
        omega
    refine ⟨fun i => ⟨c (n - 1 - i.val), hbound i⟩, ?_⟩
    ext d
    rw [P_apply]
    split_ifs with h
    · simp only
      congr 1
      omega
    · by_contra hne
      have := sigma_le_iff.mp hc d (Ne.symm hne)
      omega

/-- The left-to-right recursion `v_0 = 0, v_i = (i+1) v_{i-1} + a_i` (spec Def. 1.2):
appending a digit `a_{n+1} ≤ n+1` on the right. -/
theorem V_snoc (n : ℕ) (a : H (n + 1)) :
    V (n + 1) a = (n + 2) * V n (fun i => a i.castSucc) + (a (Fin.last n) : ℕ) := by
  unfold V
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    simp only [Fin.val_castSucc]
    rw [Nat.factorial_succ (n + 1),
      Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega))]
    ring
  · simp [Nat.div_self (Nat.factorial_pos _)]

/-- The encoding `E_n = V_n⁻¹` (register D2, spec Def. 1.4) as a structure polynomial:
every `x < (n+1)!` has a structure polynomial representable in `H_n` with value `x`. -/
theorem exists_encode {n x : ℕ} (hx : x < (n + 1).factorial) :
    ∃ c : Struk, sigma c ≤ n ∧ ev c (n + 1) = x := by
  obtain ⟨a, ha⟩ := (V_bijective n).2 ⟨x, hx⟩
  refine ⟨P n a, sigma_P_le n a, ?_⟩
  rw [← V_eq_ev]
  exact congrArg Fin.val ha

end Horimetrik
