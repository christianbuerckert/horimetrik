/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Ordnung

/-!
# The length recursion of Goodstein sequences in mixed-radix systems

`gF b d n` is the horizon at which the Goodstein sequence starting from the unit shape of
degree `d` in horizon `n` reaches `0` (register S50, `einbettung.md` E2):

`F_0(n) = n + 1`, `F_{d+1}(n) = F_d^{b_{n+1-d}}(n)` (iteration).

In the indexing of `einbettung.md` this reads `F_d(n) = F_{d-1}^{b_{n+2-d}}(n)`. The
connection with the actual sequences is proved in `Horimetrik.GoodsteinLaenge`, the growth
in `Horimetrik.GoodsteinWachstum`.
-/

namespace Horimetrik.Basen

/-- The length recursion: `F_0(n) = n + 1`, `F_{d+1}(n) = F_d^{b_{n+1-d}}(n)`. -/
def gF (b : Basis) : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | d + 1, n => (gF b d)^[b (n + 1 - d)] n

@[simp] lemma gF_zero (b : Basis) (n : ℕ) : gF b 0 n = n + 1 := rfl

lemma gF_succ (b : Basis) (d n : ℕ) : gF b (d + 1) n = (gF b d)^[b (n + 1 - d)] n := rfl

end Horimetrik.Basen
