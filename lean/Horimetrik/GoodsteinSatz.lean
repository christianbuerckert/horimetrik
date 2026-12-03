/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.GoodsteinLaenge
import Horimetrik.GoodsteinWachstum

/-!
# Goodstein sequences in the factorial system are not primitive recursive in length

This file joins the two halves (register S53):

* `Horimetrik.GoodsteinLaenge`: the Goodstein sequence starting from the unit shape of degree
  `d` in horizon `n` reaches `0` in horizon `gF b d n`;
* `Horimetrik.GoodsteinWachstum`: `gF` lies above the Ackermann function whenever
  `b_j ≥ j + 1`.

The diagonal family starts in horizon `2n + 1` from the unit shape of degree `n`, that is from
the number `(2n+2)^{\underline n}`. Its length eventually exceeds every primitive recursive
function. This is the machine-checkable counterpart of the statement that weak arithmetic
cannot prove the termination of these sequences; the unprovability itself is not formalised.
-/

namespace Horimetrik.Basen

/-- The diagonal starting point: horizon `2n + 1`, unit shape of degree `n`. -/
noncomputable def diagStart (n : ℕ) : HB Basis.fak :=
  HB.unit Basis.fak (show n < 2 * n + 1 by omega)

/-- The diagonal starting point is the number `(2n+2)^{\underline n}`. -/
theorem diagStart_val (n : ℕ) : (diagStart n).val = (2 * n + 2).descFactorial n := by
  simp [diagStart, HB.unit, HB.val, weight_fak (show n ≤ 2 * n + 1 by omega)]

/-- The length of the diagonal Goodstein sequence, in terms of the recursion `gF`. -/
theorem goodsteinLength_diagStart (n : ℕ) :
    goodsteinLength Basis.fak_mono (diagStart n) = gDiag n - (2 * n + 1) := by
  have h := goodsteinLength_unit Basis.fak_mono (show n < 2 * n + 1 by omega)
  unfold diagStart gDiag
  omega

/-- **Register S53.** The length of the Goodstein sequences of the factorial system eventually
exceeds every primitive recursive function: for primitive recursive `f` there is `N` such that
for all `n ≥ N` the sequence starting from `(2n+2)^{\underline n}` in horizon `2n + 1` takes
more than `f n` steps to reach `0`. -/
theorem exists_lt_goodsteinLength {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ N, ∀ n, N ≤ n → f n < goodsteinLength Basis.fak_mono (diagStart n) := by
  obtain ⟨N, hN⟩ := exists_lt_gDiag_sub hf
  exact ⟨N, fun n hn => by rw [goodsteinLength_diagStart]; exact hN n hn⟩

/-- In particular the length function is not primitive recursive. -/
theorem not_nat_primrec_goodsteinLength :
    ¬ Nat.Primrec fun n => goodsteinLength Basis.fak_mono (diagStart n) := by
  have h : (fun n => goodsteinLength Basis.fak_mono (diagStart n)) =
      fun n => gDiag n - (2 * n + 1) := funext goodsteinLength_diagStart
  rw [h]
  exact not_nat_primrec_gDiag_sub

end Horimetrik.Basen
