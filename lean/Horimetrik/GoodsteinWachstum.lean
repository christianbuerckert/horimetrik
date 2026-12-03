/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.GoodsteinF

/-!
# Ackermann growth of the Goodstein length recursion

For the length recursion `gF b d n` of `Horimetrik.GoodsteinF` we show:

* every `gF b d` is inflationary (`le_gF`);
* for every base sequence with `b_j ≥ j + 1` (`j ≥ 1`), in particular for the factorial
  system, `ack d k + d ≤ gF b d (k + d)` (`ack_add_le_gF`, `ack_add_le_gF_fak`);
* the diagonal `gDiag n = gF Basis.fak n (2n + 1)` (final horizon of the sequence that starts
  in horizon `2n + 1` with the unit shape of degree `n`) satisfies
  `ack n (n + 1) + n ≤ gDiag n` (`ack_add_le_gDiag`);
* the length `gDiag n - (2n + 1)` eventually dominates every primitive recursive function
  (`exists_lt_gDiag_sub`), hence neither it nor `gDiag` is primitive recursive
  (`not_nat_primrec_gDiag_sub`, `not_nat_primrec_gDiag`).
-/

namespace Horimetrik.Basen

/-- `ack (d + 1) k = (ack d)^[k + 1] 1`. -/
lemma ack_succ_eq_iterate (d k : ℕ) : ack (d + 1) k = (ack d)^[k + 1] 1 := by
  induction k with
  | zero => simp [ack_succ_zero]
  | succ k ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply' (ack d) (k + 1)]

/-- Every `gF b d` is inflationary. -/
lemma le_gF (b : Basis) : ∀ d n, n ≤ gF b d n
  | 0, n => by simp
  | d + 1, n => by
    rw [gF_succ]
    exact Function.id_le_iterate_of_id_le (fun x => le_gF b d x) _ n

/-- Iterating `ack d` against `gF b d`, given the bound for `gF b d`. -/
lemma ack_iterate_add_le (b : Basis) {d : ℕ}
    (h : ∀ x, ack d x + d ≤ gF b d (x + d)) (j y : ℕ) :
    (ack d)^[j] y + d ≤ (gF b d)^[j] (y + d) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set u := (gF b d)^[j] (y + d)
    have hu : u = (u - d) + d := by omega
    calc ack d ((ack d)^[j] y) + d ≤ ack d (u - d) + d :=
          Nat.add_le_add_right (ack_mono_right d (by omega)) d
      _ ≤ gF b d (u - d + d) := h _
      _ = gF b d u := by rw [← hu]

/-- **Ackermann bound.** For every base sequence with `b_j ≥ j + 1` (`j ≥ 1`):
`ack d k + d ≤ gF b d (k + d)`. -/
theorem ack_add_le_gF (b : Basis) (hb : ∀ j, 1 ≤ j → j + 1 ≤ b j) :
    ∀ d k, ack d k + d ≤ gF b d (k + d)
  | 0, k => by simp [ack_zero]
  | d + 1, k => by
    have ih := ack_add_le_gF b hb d
    rw [gF_succ, show k + (d + 1) + 1 - d = k + 2 by omega]
    have hit : k + 3 ≤ b (k + 2) := hb (k + 2) (by omega)
    -- more iterations do not decrease the value
    have hmono := Function.monotone_iterate_of_id_le (f := gF b d) (fun x => le_gF b d x) hit
      (k + (d + 1))
    simp only at hmono
    have h1 := ack_iterate_add_le b ih (k + 3) (k + 1)
    rw [show k + 1 + d = k + (d + 1) by omega] at h1
    -- `(ack d)^[k+3] (k+1) ≥ ack (d+1) k + 1`
    have h2 : ack (d + 1) k + 1 ≤ (ack d)^[k + 3] (k + 1) := by
      rw [ack_succ_eq_iterate, show k + 3 = 2 + (k + 1) by omega,
        Function.iterate_add_apply (ack d) 2 (k + 1)]
      have hm : (ack d)^[k + 1] 1 ≤ (ack d)^[k + 1] (k + 1) :=
        (ack_mono_right d).iterate (k + 1) (by omega)
      set z := (ack d)^[k + 1] (k + 1)
      rw [show (ack d)^[2] z = ack d (ack d z) from rfl]
      have := lt_ack_right d z
      have := lt_ack_right d (ack d z)
      omega
    omega

/-- The factorial system satisfies `b_j = j + 1`. -/
theorem ack_add_le_gF_fak (d k : ℕ) : ack d k + d ≤ gF Basis.fak d (k + d) :=
  ack_add_le_gF Basis.fak (fun j _ => by simp) d k

/-- The diagonal: final horizon of the Goodstein sequence starting in horizon `2n + 1` with the
unit shape of degree `n` (factorial system). Its length is `gDiag n - (2 * n + 1)`. -/
def gDiag (n : ℕ) : ℕ := gF Basis.fak n (2 * n + 1)

theorem ack_add_le_gDiag (n : ℕ) : ack n (n + 1) + n ≤ gDiag n := by
  have := ack_add_le_gF_fak n (n + 1)
  rwa [show n + 1 + n = 2 * n + 1 by omega] at this

theorem le_gDiag (n : ℕ) : 2 * n + 1 ≤ gDiag n := by
  have := ack_add_le_gDiag n
  have := add_lt_ack n (n + 1)
  omega

/-- **Dominance.** The length `gDiag n - (2n + 1)` eventually exceeds every primitive recursive
function. -/
theorem exists_lt_gDiag_sub {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ N, ∀ n, N ≤ n → f n < gDiag n - (2 * n + 1) := by
  have hg : Nat.Primrec fun n => f n + (2 * n + 1) := by
    rw [← Primrec.nat_iff] at hf ⊢
    exact Primrec.nat_add.comp hf
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (Primrec.const 1))
  obtain ⟨m, hm⟩ := exists_lt_ack_of_nat_primrec hg
  refine ⟨m, fun n hn => ?_⟩
  have h1 := hm n
  have h2 : ack m n ≤ ack n (n + 1) := ack_le_ack hn (by omega)
  have h3 := ack_add_le_gDiag n
  omega

/-- The length of the diagonal Goodstein sequences is not primitive recursive. -/
theorem not_nat_primrec_gDiag_sub : ¬ Nat.Primrec fun n => gDiag n - (2 * n + 1) := by
  intro h
  obtain ⟨N, hN⟩ := exists_lt_gDiag_sub h
  exact lt_irrefl _ (hN N le_rfl)

/-- The final horizon of the diagonal Goodstein sequences is not primitive recursive. -/
theorem not_nat_primrec_gDiag : ¬ Nat.Primrec gDiag := by
  intro h
  apply not_nat_primrec_gDiag_sub
  rw [← Primrec.nat_iff] at h ⊢
  exact Primrec.nat_sub.comp h
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))

end Horimetrik.Basen
