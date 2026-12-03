/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.GoodsteinSatz

/-!
# An Ackermann upper bound for the Goodstein length recursion

`Horimetrik.GoodsteinWachstum` bounds the length recursion `gF Basis.fak d` from below by the
Ackermann function. Here we prove the matching upper bound, so the lengths grow exactly like
the Ackermann hierarchy (up to a linear change of the level):

* `gF Basis.fak d n < ack (3 * d + 1) n` (`gF_fak_lt_ack_three`), hence also
  `gF Basis.fak d n < ack (4 * d + 1) n` (`gF_fak_lt_ack`);
* the sandwich `ack d k + d ≤ gF Basis.fak d (k + d) < ack (4 * d + 1) (k + d)`
  (`ack_add_le_gF_fak_lt_ack`);
* the length of the Goodstein sequence starting from the unit shape of degree `d` in horizon
  `n > d` is below `ack (4 * d + 1) n` (`goodsteinLength_unit_lt_ack`);
* every single level `gF Basis.fak d` is primitive recursive (`nat_primrec_gF_fak`), while the
  diagonal is not (`not_nat_primrec_gDiag`).
-/

namespace Horimetrik.Basen

/-- `k ≤ f^[k] 1` for every strictly inflationary `f`. -/
lemma le_iterate_one {f : ℕ → ℕ} (hf : ∀ x, x < f x) (k : ℕ) : k ≤ f^[k] 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf _))

/-- Iterates of a function below the monotone function `ack m` stay below the iterates of
`ack m`. -/
lemma iterate_le_ack_iterate {g : ℕ → ℕ} {m : ℕ} (h : ∀ x, g x < ack m x) (j y : ℕ) :
    g^[j] y ≤ (ack m)^[j] y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).le.trans (ack_mono_right m ih)

/-- **Sharper Ackermann upper bound.** `gF Basis.fak d n < ack (3 * d + 1) n`. -/
theorem gF_fak_lt_ack_three : ∀ d n, gF Basis.fak d n < ack (3 * d + 1) n
  | 0, n => by simp [ack_one]
  | d + 1, n => by
    set m := 3 * d + 1 with hm
    have ih : ∀ x, gF Basis.fak d x < ack m x := gF_fak_lt_ack_three d
    rw [gF_succ, Basis.fak_apply]
    have hinf : ∀ x, x < ack m x := lt_ack_right m
    -- at most `n + 2` iterations
    have h1 := iterate_le_ack_iterate ih (n + 1 - d + 1) n
    have h2 : (ack m)^[n + 1 - d + 1] n ≤ (ack m)^[n + 2] n :=
      Function.monotone_iterate_of_id_le (f := ack m) (fun x => (hinf x).le)
        (show n + 1 - d + 1 ≤ n + 2 by omega) n
    -- start from `1` instead of `n`
    have h3 : (ack m)^[n + 2] n ≤ ack (m + 1) (2 * n + 1) := by
      have e : ack (m + 1) (2 * n + 1) = (ack m)^[n + 2] ((ack m)^[n] 1) := by
        rw [ack_succ_eq_iterate, ← Function.iterate_add_apply,
          show n + 2 + n = 2 * n + 1 + 1 by omega]
      rw [e]
      exact (ack_mono_right m).iterate (n + 2) (le_iterate_one hinf n)
    -- `2n + 1 < ack 2 n`, then nest
    have h4 : ack (m + 1) (2 * n + 1) ≤ ack (m + 1) (ack 2 n) :=
      ack_mono_right (m + 1) (by rw [ack_two]; omega)
    have h5 := ack_ack_lt_ack_max_add_two (m + 1) 2 n
    rw [show max (m + 1) 2 + 2 = 3 * (d + 1) + 1 by omega] at h5
    omega

/-- **Ackermann upper bound.** `gF Basis.fak d n < ack (4 * d + 1) n`. -/
theorem gF_fak_lt_ack (d n : ℕ) : gF Basis.fak d n < ack (4 * d + 1) n :=
  (gF_fak_lt_ack_three d n).trans_le (ack_mono_left n (by omega))

/-- **Sandwich.** The length recursion of the factorial system lies between two levels of the
Ackermann hierarchy. -/
theorem ack_add_le_gF_fak_lt_ack (d k : ℕ) :
    ack d k + d ≤ gF Basis.fak d (k + d) ∧ gF Basis.fak d (k + d) < ack (4 * d + 1) (k + d) :=
  ⟨ack_add_le_gF_fak d k, gF_fak_lt_ack d (k + d)⟩

/-- The Goodstein sequence starting from the unit shape of degree `d` in horizon `n > d`
reaches `0` in fewer than `ack (4 * d + 1) n` steps. -/
theorem goodsteinLength_unit_lt_ack {n d : ℕ} (hd : d < n) :
    goodsteinLength Basis.fak_mono (HB.unit Basis.fak hd) < ack (4 * d + 1) n := by
  have h := goodsteinLength_unit Basis.fak_mono hd
  have := gF_fak_lt_ack d n
  omega

/-- Every single level `gF Basis.fak d` is primitive recursive (bounded iteration). -/
theorem primrec_gF_fak : ∀ d, Primrec (gF Basis.fak d)
  | 0 => by
    change Primrec fun n => n + 1
    exact Primrec.succ
  | d + 1 => by
    have ih := primrec_gF_fak d
    change Primrec fun n => (gF Basis.fak d)^[n + 1 - d + 1] n
    exact Primrec.nat_iterate
      (Primrec.succ.comp (Primrec.nat_sub.comp Primrec.succ (Primrec.const d)))
      Primrec.id (ih.comp Primrec.snd).to₂

/-- Every single level `gF Basis.fak d` is primitive recursive; by `not_nat_primrec_gDiag` the
diagonal `n ↦ gF Basis.fak n (2n + 1)` is not. -/
theorem nat_primrec_gF_fak (d : ℕ) : Nat.Primrec (gF Basis.fak d) :=
  Primrec.nat_iff.mp (primrec_gF_fak d)

end Horimetrik.Basen
