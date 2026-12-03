/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.GoodsteinSatz

/-!
# Unbounded bases alone do not make Goodstein sequences long

In the factorial system the Goodstein lengths outgrow every primitive recursive function
(`Horimetrik.GoodsteinSatz`). This file shows that unboundedness of the base sequence is not
the reason: for the slowly growing bases `b_j = ⌊log₂ j⌋ + 2` every Goodstein length is
bounded by an explicit primitive recursive function of the starting horizon.

Results, for every monotone base sequence `b`:
* a shape representable in `H_n^b` stays representable in every larger horizon
  (`Representable.mono`);
* **the trap in a fixed horizon:** if `n + V_H(c) ≤ H` for the starting element `(n, c)`, the
  sequence reaches `0` after at most `V_H(c)` steps (`goodsteinLength_le_evb`). Up to then all
  horizons stay `≤ H`, where the shape order is the value order, so every step lowers `V_H`;
* the size of `V_H`: `V_H(c) < W_H(n) ≤ b_H^n` for `c` representable in `H_n^b`, `n ≤ H`
  (`evb_lt_weight`, `weight_le_pow`).

For the logarithmic bases (`Basis.log2`, monotone and unbounded) with `H = 2^m`,
`m = 4(n+1)^2`, this gives `goodsteinLength < 2^{4(n+1)^2}` (`goodsteinLength_log2_lt`), so
the lengths are bounded by a primitive recursive function of the horizon
(`exists_primrec_bound_log2`). In the factorial system no such bound exists
(`not_exists_primrec_bound_fak`).
-/

namespace Horimetrik.Basen

variable {b : Basis}

/-! ### Monotone bases -/

/-- For a monotone base sequence, `b_i ≤ b_j` for `1 ≤ i ≤ j`. -/
lemma Basis.Mono.le (hb : b.Mono) {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : b i ≤ b j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => rfl
  | succ k ih => exact (ih (by omega)).trans (hb _ (by omega))

/-- **Leading zeros:** for a monotone base sequence, a shape representable in `H_n^b` is
representable in every larger horizon. -/
lemma Representable.mono (hb : b.Mono) {n m : ℕ} {c : Struk} (h : n ≤ m)
    (hc : Representable b n c) : Representable b m c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact hc
  | succ k ih => exact (ih (by omega)).succ hb

/-! ### The trap in a fixed horizon -/

/-- **The trap in a fixed horizon.** If the starting element `(n, c)` satisfies
`n + V_H(c) ≤ H`, the Goodstein sequence reaches `0` after at most `V_H(c)` steps. -/
theorem goodsteinLength_le_evb (hb : b.Mono) (x : HB b) {H : ℕ}
    (h : x.n + evb b H x.c ≤ H) : goodsteinLength hb x ≤ evb b H x.c := by
  set V := evb b H x.c with hV
  by_contra hL
  rw [not_le] at hL
  -- along the first `V` steps the shape stays representable in `H` and `V_H` drops
  have key : ∀ t, t ≤ V → Representable b H ((goodsteinStep hb)^[t] x).c ∧
      evb b H ((goodsteinStep hb)^[t] x).c + t ≤ V := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨x.valid.mono hb (by omega), by simp [hV]⟩
    | succ t ih =>
      intro ht
      obtain ⟨hrep, hle⟩ := ih (by omega)
      have hne := goodsteinLength_ne_zero hb x (k := t) (by omega)
      have hn := goodsteinLength_iterate_n hb x (k := t + 1) (by omega)
      have hrep' : Representable b H ((goodsteinStep hb)^[t + 1] x).c :=
        ((goodsteinStep hb)^[t + 1] x).valid.mono hb (by omega)
      refine ⟨hrep', ?_⟩
      have hlt : evb b H ((goodsteinStep hb)^[t + 1] x).c <
          evb b H ((goodsteinStep hb)^[t] x).c := by
        refine (evb_lt_evb_iff hrep' hrep).mpr ?_
        rw [Function.iterate_succ_apply']
        exact goodsteinStep_shapeLt hb hne
      omega
  obtain ⟨hrep, hle⟩ := key V le_rfl
  have h0 : evb b H ((goodsteinStep hb)^[V] x).c = 0 := by omega
  exact goodsteinLength_ne_zero hb x hL
    (eq_of_evb_eq hrep (fun d hd => absurd rfl hd) (by rw [h0, evb_zero]))

/-! ### The size of `V_H` -/

/-- Digit bounds below the weight: `∑_{d<n} c_d W_H(d) < W_H(n)` if `c_d < b_{H-d}`. -/
lemma sum_lt_weight {H : ℕ} (c : Struk) :
    ∀ n, (∀ d < n, c d < b (H - d)) →
      ∑ d ∈ Finset.range n, c d * weight b H d < weight b H n
  | 0, _ => by simp
  | n + 1, h => by
    rw [Finset.sum_range_succ, weight_succ_right]
    have ih := sum_lt_weight c n fun d hd => h d (by omega)
    have hc := h n (by omega)
    calc ∑ d ∈ Finset.range n, c d * weight b H d + c n * weight b H n
        < weight b H n + c n * weight b H n := by omega
      _ = (c n + 1) * weight b H n := by ring
      _ ≤ b (H - n) * weight b H n := Nat.mul_le_mul_right _ hc
      _ = weight b H n * b (H - n) := mul_comm _ _

/-- **`V_H(c) < W_H(n)`** for `c` representable in `H_n^b` and `n ≤ H`. -/
theorem evb_lt_weight (hb : b.Mono) {n H : ℕ} {c : Struk} (hc : Representable b n c)
    (hnH : n ≤ H) : evb b H c < weight b H n := by
  have hsupp : c.support ⊆ Finset.range n := fun d hd =>
    Finset.mem_range.mpr (hc d (Finsupp.mem_support_iff.mp hd)).1
  rw [evb_eq_sum_range H c hsupp]
  refine sum_lt_weight c n fun d hd => ?_
  have h2 := b.two_le (H - d) (by omega)
  by_cases h0 : c d = 0
  · omega
  · exact (hc d h0).2.trans_le (hb.le (by omega) (by omega))

/-- **`W_H(n) ≤ b_H^n`** for `n ≤ H`. -/
theorem weight_le_pow (hb : b.Mono) {n H : ℕ} (hnH : n ≤ H) : weight b H n ≤ (b H) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [weight_succ_right, pow_succ]
    exact Nat.mul_le_mul (ih (by omega)) (hb.le (by omega) (by omega))

/-! ### Logarithmic bases -/

/-- The logarithmic base sequence `b_j = ⌊log₂ j⌋ + 2`. -/
def Basis.log2 : Basis := ⟨fun j => Nat.log 2 j + 2, fun _ _ => by omega⟩

@[simp] lemma Basis.log2_apply (j : ℕ) : Basis.log2 j = Nat.log 2 j + 2 := rfl

lemma Basis.log2_mono : Basis.log2.Mono := fun j _ => by
  simp only [Basis.log2_apply]
  have := Nat.log_mono_right (b := 2) (show j ≤ j + 1 by omega)
  omega

/-- The logarithmic bases are unbounded. -/
lemma Basis.log2_unbounded : ∀ k, ∃ j, k ≤ Basis.log2 j := fun k =>
  ⟨2 ^ k, by simp [Nat.log_pow]⟩

/-- `4a² + 2 ≤ 16^a` for `a ≥ 1`. -/
lemma four_sq_add_two_le (a : ℕ) (ha : 1 ≤ a) : 4 * a ^ 2 + 2 ≤ 2 ^ (4 * a) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha'
    · norm_num
    · have := ih ha'
      rw [show 4 * (a + 1) = 4 * a + 4 by ring, pow_add]
      nlinarith

/-- `(m+2)^n + n ≤ 2^m` for `m = 4(n+1)^2`. -/
lemma pow_add_le_two_pow (n : ℕ) :
    (4 * (n + 1) ^ 2 + 2) ^ n + n ≤ 2 ^ (4 * (n + 1) ^ 2) := by
  set m := 4 * (n + 1) ^ 2
  have hk : m + 2 ≤ 2 ^ (4 * (n + 1)) := four_sq_add_two_le (n + 1) (by omega)
  have h1 : n ≤ (m + 2) ^ n * (m + 1) := by
    have := Nat.lt_two_pow_self (n := n)
    have := Nat.pow_le_pow_left (show 2 ≤ m + 2 by omega) n
    nlinarith
  have h2 : (m + 2) ^ (n + 1) ≤ 2 ^ m := by
    calc (m + 2) ^ (n + 1) ≤ (2 ^ (4 * (n + 1))) ^ (n + 1) := Nat.pow_le_pow_left hk _
      _ = 2 ^ m := by rw [← pow_mul]; congr 1; ring
  rw [pow_succ] at h2
  nlinarith

/-- **Logarithmic bases give short Goodstein sequences:** every Goodstein sequence of
`b_j = ⌊log₂ j⌋ + 2` starting in horizon `n` reaches `0` in fewer than `2^{4(n+1)^2}` steps. -/
theorem goodsteinLength_log2_lt (x : HB Basis.log2) :
    goodsteinLength Basis.log2_mono x < 2 ^ (4 * (x.n + 1) ^ 2) := by
  have hP := pow_add_le_two_pow x.n
  set m := 4 * (x.n + 1) ^ 2
  have hnm : x.n ≤ 2 ^ m := by omega
  have hV := evb_lt_weight Basis.log2_mono x.valid hnm
  have hW := weight_le_pow Basis.log2_mono (b := Basis.log2) (n := x.n) hnm
  have hbH : Basis.log2 (2 ^ m) = m + 2 := by simp [Nat.log_pow]
  rw [hbH] at hW
  have hL := goodsteinLength_le_evb Basis.log2_mono x (H := 2 ^ m) (by omega)
  omega

/-- The bound `n ↦ 2^{4(n+1)^2}` is primitive recursive. -/
lemma nat_primrec_bound : Nat.Primrec fun n => 2 ^ (4 * (n + 1) ^ 2) := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  rw [← Primrec.nat_iff]
  have hsq : Primrec fun n : ℕ => (n + 1) ^ 2 :=
    hpow.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)
  exact hpow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 4) hsq)

/-- **Unbounded but tame:** for the logarithmic bases the Goodstein lengths are bounded by a
primitive recursive function of the starting horizon. -/
theorem exists_primrec_bound_log2 :
    ∃ g, Nat.Primrec g ∧ ∀ x : HB Basis.log2, goodsteinLength Basis.log2_mono x ≤ g x.n :=
  ⟨_, nat_primrec_bound, fun x => (goodsteinLength_log2_lt x).le⟩

/-- **The factorial system is not tame:** no primitive recursive function of the starting
horizon bounds its Goodstein lengths. -/
theorem not_exists_primrec_bound_fak :
    ¬ ∃ g, Nat.Primrec g ∧ ∀ x : HB Basis.fak, goodsteinLength Basis.fak_mono x ≤ g x.n := by
  rintro ⟨g, hg, hbound⟩
  have hf : Nat.Primrec fun n => g (2 * n + 1) := by
    rw [← Primrec.nat_iff] at hg ⊢
    exact hg.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (Primrec.const 1))
  obtain ⟨N, hN⟩ := exists_lt_goodsteinLength hf
  have h1 := hN N le_rfl
  have h2 := hbound (diagStart N)
  have hn : (diagStart N).n = 2 * N + 1 := rfl
  rw [hn] at h2
  omega

end Horimetrik.Basen
