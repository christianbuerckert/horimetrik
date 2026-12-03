/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.GoodsteinLaenge

/-!
# The final horizon of Goodstein sequences is a Hardy hierarchy

A shape `c` stands for the ordinal `α = ∑ ω^d · c_d < ω^ω` (`Horimetrik.Basen.toOrd`). We
equip the limit ordinals below `ω^ω` with the fundamental sequences

`(α + ω^{d+1})[n] = α + ω^d · b_{n+1-d}`   (`α` with all exponents `≥ d + 1`)

and consider the Hardy hierarchy `H_0(n) = n`, `H_{α+1}(n) = H_α(n+1)`, `H_λ(n) = H_{λ[n]}(n)`.

* `gEnd b c n` is the closed form `F_{N-1}^{c_{N-1}} ∘ ⋯ ∘ F_0^{c_0} (n)` for any `N` above the
  support of `c` (`gEnd_eq_iterGF`: the value does not depend on `N`);
* it satisfies the three Hardy equations (`gEnd_zero`, `gEnd_succ`, `gEnd_limit`), the unit
  equation `gEnd b (e_d) = gF b d` (`gEnd_single`) and the chaining rule for a lower and an
  upper part (`gEnd_add`);
* for monotone `b` it is the final horizon of the Goodstein sequence (`goodsteinLength_eq_gEnd`);
* **uniqueness:** every function satisfying the three Hardy equations equals `gEnd b`
  (`hardy_unique`), by well-founded induction along `shapeLt`.

Hence the final horizon of a Goodstein sequence *is* the Hardy hierarchy to these fundamental
sequences (`goodsteinLength_eq_hardy`).
-/

namespace Horimetrik.Basen

variable {b : Basis}

/-! ### `iterGF` on split shapes -/

/-- If `c` vanishes below `N`, `iterGF` is the identity. -/
lemma iterGF_of_vanish {c : Struk} {N : ℕ} (h : ∀ j < N, c j = 0) (m : ℕ) :
    iterGF b c N m = m := by
  induction N with
  | zero => rfl
  | succ N ih => rw [iterGF, h N (by omega), Function.iterate_zero_apply, ih (fun j hj => h j (by omega))]

/-- Raising `N` beyond the support does not change `iterGF`. -/
lemma iterGF_stable {c : Struk} {N : ℕ} (hc : ∀ i ∈ c.support, i < N) (m : ℕ) :
    ∀ M, N ≤ M → iterGF b c M m = iterGF b c N m := by
  intro M hM
  induction M with
  | zero => obtain rfl : N = 0 := by omega
            rfl
  | succ M ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hM) with h | h
    · have hcM : c M = 0 := by
        by_contra hne
        have := hc M (Finsupp.mem_support_iff.mpr hne)
        omega
      rw [iterGF, hcM, Function.iterate_zero_apply, ih (by omega)]
    · rw [h]

/-- **Chaining in `iterGF`:** for `lo` up to `d` and `hi` from `d` on, the digits of `lo` act
first (on the shared digit `d` the iterates commute). -/
lemma iterGF_add {d : ℕ} {lo hi : Struk} (hlo : ∀ i ∈ lo.support, i ≤ d) (hhi : AboveEq d hi)
    (m : ℕ) : ∀ N, d + 1 ≤ N → iterGF b (lo + hi) N m = iterGF b hi N (iterGF b lo (d + 1) m) := by
  have lo0 : ∀ j, d < j → lo j = 0 := fun j hj => by
    by_contra hne
    have := hlo j (Finsupp.mem_support_iff.mpr hne)
    omega
  have hi0 : ∀ j, j < d → hi j = 0 := fun j hj => by
    by_contra hne
    have := hhi j (Finsupp.mem_support_iff.mpr hne)
    omega
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hN) with h | h
    · rw [iterGF, iterGF, ih (by omega), Finsupp.coe_add, Pi.add_apply, lo0 N (by omega),
        zero_add]
    · obtain rfl : N = d := by omega
      rw [iterGF, iterGF, iterGF, iterGF_of_vanish (c := hi) (fun j hj => hi0 j hj),
        Finsupp.coe_add, Pi.add_apply, add_comm, Function.iterate_add_apply]
      congr 2
      exact iterGF_congr (fun j hj => by
        rw [Finsupp.coe_add, Pi.add_apply, hi0 j hj, add_zero]) m

lemma iterGF_single (d a m : ℕ) : iterGF b (Finsupp.single d a) (d + 1) m = (gF b d)^[a] m := by
  rw [iterGF, Finsupp.single_eq_same,
    iterGF_of_vanish (fun j hj => Finsupp.single_eq_of_ne (by omega))]

/-! ### The closed form of the final horizon -/

/-- The final horizon in closed form: `F_{N-1}^{c_{N-1}} ∘ ⋯ ∘ F_0^{c_0} (n)` with `N` above the
support of `c`. -/
noncomputable def gEnd (b : Basis) (c : Struk) (n : ℕ) : ℕ :=
  iterGF b c (c.support.sup id + 1) n

/-- `gEnd` does not depend on the choice of `N` above the support. -/
theorem gEnd_eq_iterGF {c : Struk} {N : ℕ} (hc : ∀ i ∈ c.support, i < N) (n : ℕ) :
    gEnd b c n = iterGF b c N n := by
  have hs : ∀ i ∈ c.support, i < c.support.sup id + 1 := fun i hi =>
    Finset.mem_range.mp (support_subset_range_sup c hi)
  rw [gEnd, ← iterGF_stable hs n (max N (c.support.sup id + 1)) (le_max_right _ _),
    iterGF_stable hc n _ (le_max_left _ _)]

/-- **(1)** `H_0(n) = n`. -/
@[simp] theorem gEnd_zero (n : ℕ) : gEnd b 0 n = n :=
  iterGF_of_vanish (fun _ _ => rfl) n

/-- **(4)** The unit shapes: `gEnd b (e_d) = F_d`. -/
theorem gEnd_single (d n : ℕ) : gEnd b (Finsupp.single d 1) n = gF b d n := by
  rw [gEnd_eq_iterGF (N := d + 1) (fun i hi => by
      rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hi
      split_ifs at hi with h
      · omega
      · exact absurd rfl hi),
    iterGF_single, Function.iterate_one]

/-- `a` copies of digit `d`: `gEnd b (a · e_d) = F_d^a`. -/
theorem gEnd_single' (d a n : ℕ) : gEnd b (Finsupp.single d a) n = (gF b d)^[a] n := by
  rw [gEnd_eq_iterGF (N := d + 1) (fun i hi => by
      rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hi
      split_ifs at hi with h
      · omega
      · exact absurd rfl hi),
    iterGF_single]

/-- **Chaining**, overlapping form: for `lo` up to `d` and `hi` from `d` on,
`gEnd b (lo + hi) = gEnd b hi ∘ gEnd b lo`. -/
theorem gEnd_add_of_le {d : ℕ} {lo hi : Struk} (hlo : ∀ i ∈ lo.support, i ≤ d)
    (hhi : AboveEq d hi) (n : ℕ) : gEnd b (lo + hi) n = gEnd b hi (gEnd b lo n) := by
  set N := d + 1 + (hi.support.sup id + 1)
  have hsh : ∀ i ∈ hi.support, i < N := fun i hi' => by
    have := Finset.mem_range.mp (support_subset_range_sup hi hi'); omega
  have hsum : ∀ i ∈ (lo + hi).support, i < N := fun i hi' => by
    rcases Finset.mem_union.mp (Finsupp.support_add hi') with h | h
    · have := hlo i h; omega
    · exact hsh i h
  rw [gEnd_eq_iterGF hsum, gEnd_eq_iterGF hsh,
    gEnd_eq_iterGF (N := d + 1) (fun i hi => Nat.lt_succ_of_le (hlo i hi)),
    iterGF_add hlo hhi n N (by omega)]

/-- **(5) Chaining:** for `lo` below `d` and `hi` above `d`,
`gEnd b (lo + hi) = gEnd b hi ∘ gEnd b lo`. -/
theorem gEnd_add {d : ℕ} {lo hi : Struk} (hlo : ∀ i ∈ lo.support, i < d) (hhi : AboveEq d hi)
    (n : ℕ) : gEnd b (lo + hi) n = gEnd b hi (gEnd b lo n) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : lo = 0 := by
      ext i; by_contra h
      exact absurd (hlo i (Finsupp.mem_support_iff.mpr h)) (by omega)
    rw [zero_add, gEnd_zero]
  · exact gEnd_add_of_le (d := d - 1) (fun i hi => by have := hlo i hi; omega)
      (hhi.mono (by omega)) n

lemma support_single_le (d a : ℕ) : ∀ i ∈ (Finsupp.single d a : Struk).support, i ≤ d :=
  fun i hi => by
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hi
    split_ifs at hi with h
    · omega
    · exact absurd rfl hi

/-- `a` copies of digit `d` below a shape from `d` on act first. -/
theorem gEnd_single_add {d a : ℕ} {hi : Struk} (hhi : AboveEq d hi) (n : ℕ) :
    gEnd b (Finsupp.single d a + hi) n = gEnd b hi ((gF b d)^[a] n) := by
  rw [gEnd_add_of_le (support_single_le d a) hhi, gEnd_single']

/-- **(2) Successor:** `H_{α+1}(n) = H_α(n+1)`. -/
theorem gEnd_succ (c : Struk) (n : ℕ) : gEnd b (c + Finsupp.single 0 1) n = gEnd b c (n + 1) := by
  rw [add_comm, gEnd_single_add (fun i _ => Nat.zero_le i), Function.iterate_one, gF_zero]

/-- **(3) Limit:** for `hi` above `d + 1`,
`H_{hi + ω^{d+1}}(n) = H_{hi + ω^d · b_{n+1-d}}(n)`. -/
theorem gEnd_limit {d : ℕ} {hi : Struk} (hhi : AboveEq (d + 1) hi) (n : ℕ) :
    gEnd b (hi + Finsupp.single (d + 1) 1) n =
      gEnd b (hi + Finsupp.single d (b (n + 1 - d))) n := by
  rw [add_comm hi, add_comm hi, gEnd_single_add hhi, gEnd_single_add (hhi.mono (by omega)),
    Function.iterate_one, gF_succ]

/-! ### The final horizon of Goodstein sequences -/

/-- **(6)** For monotone `b` the final horizon of the Goodstein sequence of `x` is `gEnd b x.c x.n`. -/
theorem goodsteinLength_eq_gEnd (hb : b.Mono) (x : HB b) :
    x.n + goodsteinLength hb x = gEnd b x.c x.n := by
  rw [goodsteinLength_eq_iterGF hb x,
    gEnd_eq_iterGF (fun i hi => (x.valid i (Finsupp.mem_support_iff.mp hi)).1)]

/-! ### Uniqueness: the Hardy hierarchy -/

/-- The Hardy equations for the fundamental sequences
`(α + ω^{d+1})[n] = α + ω^d · b_{n+1-d}`. -/
structure IsHardy (b : Basis) (H : Struk → ℕ → ℕ) : Prop where
  /-- `H_0(n) = n` -/
  zero : ∀ n, H 0 n = n
  /-- `H_{α+1}(n) = H_α(n+1)` -/
  succ : ∀ c n, H (c + Finsupp.single 0 1) n = H c (n + 1)
  /-- `H_{α+ω^{d+1}}(n) = H_{α+ω^d·b_{n+1-d}}(n)` for `α` above `d + 1` -/
  limit : ∀ d hi n, AboveEq (d + 1) hi →
    H (hi + Finsupp.single (d + 1) 1) n = H (hi + Finsupp.single d (b (n + 1 - d))) n

/-- `gEnd b` satisfies the Hardy equations. -/
theorem gEnd_isHardy (b : Basis) : IsHardy b (gEnd b) :=
  ⟨gEnd_zero, gEnd_succ, fun _ _ n hhi => gEnd_limit hhi n⟩

/-- **(7) Uniqueness:** every function satisfying the Hardy equations is `gEnd b`. -/
theorem hardy_unique {H : Struk → ℕ → ℕ} (hH : IsHardy b H) : H = gEnd b := by
  funext c
  induction c using shapeLt_wellFounded.induction with
  | _ c ih =>
    funext n
    by_cases hc : c = 0
    · subst hc; rw [hH.zero, gEnd_zero]
    by_cases h0 : c 0 = 0
    · -- limit case: the lowest index is `d + 1`
      obtain ⟨hlow, hbelow⟩ := lowIdx_spec hc
      obtain ⟨d, hd⟩ : ∃ d, lowIdx c = d + 1 :=
        ⟨lowIdx c - 1, by
          rcases Nat.eq_zero_or_pos (lowIdx c) with h | h
          · rw [h] at hlow; exact absurd h0 hlow
          · omega⟩
      rw [hd] at hlow hbelow
      set hi := c - Finsupp.single (d + 1) 1 with hhi_def
      have hhi_apply : ∀ i, hi i = c i - Finsupp.single (d + 1) 1 i := fun i => by
        rw [hhi_def, Finsupp.coe_tsub, Pi.sub_apply]
      have hle : Finsupp.single (d + 1) 1 ≤ c := Finsupp.single_le_iff.mpr (by omega)
      have hsplit : c = hi + Finsupp.single (d + 1) 1 := (tsub_add_cancel_of_le hle).symm
      have hhi : AboveEq (d + 1) hi := fun i hi' => by
        rw [Finsupp.mem_support_iff, hhi_apply] at hi'
        by_contra hlt
        rw [hbelow i (by omega)] at hi'
        exact hi' (Nat.zero_sub _)
      set a := b (n + 1 - d)
      have hlt : shapeLt (hi + Finsupp.single d a) c := by
        refine ⟨d + 1, ?_, fun e he => ?_⟩
        · conv_rhs => rw [hsplit]
          simp
        · conv_rhs => rw [hsplit]
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
      rw [hsplit, hH.limit d hi n hhi, gEnd_limit hhi, ih _ hlt]
    · -- successor case
      set c' := c - Finsupp.single 0 1
      have hle : Finsupp.single 0 1 ≤ c := Finsupp.single_le_iff.mpr (by omega)
      have hsplit : c = c' + Finsupp.single 0 1 := (tsub_add_cancel_of_le hle).symm
      have hlt : shapeLt c' c := by
        refine ⟨0, ?_, fun e he => ?_⟩
        · conv_rhs => rw [hsplit]
          simp
        · conv_rhs => rw [hsplit]
          simp [show (0 : ℕ) ≠ e by omega]
      rw [hsplit, hH.succ, gEnd_succ, ih _ hlt]

/-- **The final horizon is the Hardy hierarchy:** for monotone `b` and any `H` satisfying the
Hardy equations for the fundamental sequences `(α + ω^{d+1})[n] = α + ω^d · b_{n+1-d}`, the
Goodstein sequence of `x = (n, c)` reaches `0` in horizon `H_c(n)`. -/
theorem goodsteinLength_eq_hardy (hb : b.Mono) {H : Struk → ℕ → ℕ} (hH : IsHardy b H)
    (x : HB b) : x.n + goodsteinLength hb x = H x.c x.n := by
  rw [hardy_unique hH, goodsteinLength_eq_gEnd hb x]

end Horimetrik.Basen
