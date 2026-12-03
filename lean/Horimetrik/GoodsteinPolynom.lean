/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.GoodsteinSchwelle

/-!
# Polynomial bases make Goodstein sequences long

`Horimetrik.GoodsteinSchwelle` shows that the logarithmic bases `b_j = ⌊log₂ j⌋ + 2` give
Goodstein lengths bounded by a primitive recursive function of the starting horizon. This file
locates the threshold: already bases of polynomial size `b_j ≥ j^{1/p}` give lengths of
Ackermann size.

Results, for every monotone base sequence `b`:
* **the trap criterion:** if a primitive recursive `f` yields for every `n` a horizon `H` with
  `n ≤ H ≤ f n` and `b_H^n + n ≤ H`, the lengths are bounded by a primitive recursive function
  of the starting horizon (`exists_primrec_bound_of_trap`); the logarithmic bases are a special
  case (`exists_primrec_bound_log2'`);
* strict monotonicity `F_d(x) < F_d(y)` for `d ≤ x + 1`, `x < y` (`gF_lt_gF`) and the lower
  bound `n + b_{n+2-k}^k ≤ F_k(n)` for `k ≤ n + 1` (`add_pow_le_gF`);
* **polynomial bases grow like Ackermann:** if `p ≥ 1` and `j ≤ b_j^p` for `j ≥ 1`, then
  `A(d,k)^p + (p + d - 1) ≤ F_{p+d}(k^p + (p + d - 1))` (`ack_pow_le_gF`);
* hence no primitive recursive function of the starting horizon bounds the lengths
  (`not_exists_primrec_bound_of_pow`), for instance for `b_j = ⌊√j⌋ + 2`
  (`not_exists_primrec_bound_sqrt`).
-/

namespace Horimetrik.Basen

variable {b : Basis}

/-! ### The trap criterion -/

/-- **The trap criterion.** If a primitive recursive `f` yields for every `n` a horizon `H`
with `n ≤ H ≤ f n` and `b_H^n + n ≤ H`, the Goodstein lengths are bounded by a primitive
recursive function of the starting horizon. -/
theorem exists_primrec_bound_of_trap (hb : b.Mono) {f : ℕ → ℕ} (hf : Nat.Primrec f)
    (hH : ∀ n, ∃ H, n ≤ H ∧ H ≤ f n ∧ (b H) ^ n + n ≤ H) :
    ∃ g, Nat.Primrec g ∧ ∀ x : HB b, goodsteinLength hb x ≤ g x.n := by
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨H, hnH, hHf, hpow⟩ := hH x.n
  have hV := evb_lt_weight hb x.valid hnH
  have hW := weight_le_pow hb (b := b) (n := x.n) hnH
  have hL := goodsteinLength_le_evb hb x (H := H) (by omega)
  omega

/-- The logarithmic bases as a special case of the trap criterion. -/
theorem exists_primrec_bound_log2' :
    ∃ g, Nat.Primrec g ∧ ∀ x : HB Basis.log2, goodsteinLength Basis.log2_mono x ≤ g x.n := by
  refine exists_primrec_bound_of_trap Basis.log2_mono nat_primrec_bound fun n => ?_
  have hP := pow_add_le_two_pow n
  have hbH : Basis.log2 (2 ^ (4 * (n + 1) ^ 2)) = 4 * (n + 1) ^ 2 + 2 := by simp [Nat.log_pow]
  exact ⟨_, by omega, le_rfl, by rw [hbH]; exact hP⟩

/-! ### Monotonicity and a first lower bound of `gF` -/

/-- Iterates of an inflationary function that is strictly monotone above `a` are strictly
monotone above `a`. -/
lemma iterate_lt_iterate {f : ℕ → ℕ} {a : ℕ} (hinf : ∀ x, x ≤ f x)
    (h : ∀ x y, a ≤ x → x < y → f x < f y) :
    ∀ j {x y}, a ≤ x → x < y → f^[j] x < f^[j] y
  | 0, _, _, _, hxy => hxy
  | j + 1, x, y, hx, hxy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := Function.id_le_iterate_of_id_le hinf j x
    exact h _ _ (by simp only [id] at this; omega) (iterate_lt_iterate hinf h j hx hxy)

/-- **Strict monotonicity:** `F_d(x) < F_d(y)` for `d ≤ x + 1` and `x < y`. -/
theorem gF_lt_gF (hb : b.Mono) : ∀ d {x y}, d ≤ x + 1 → x < y → gF b d x < gF b d y
  | 0, x, y, _, hxy => by simp [hxy]
  | d + 1, x, y, hx, hxy => by
    rw [gF_succ, gF_succ]
    have h1 := iterate_lt_iterate (a := d - 1) (le_gF b d)
      (fun u v hu huv => gF_lt_gF hb d (by omega) huv) (b (x + 1 - d)) (x := x) (y := y)
      (by omega) hxy
    have hc : b (x + 1 - d) ≤ b (y + 1 - d) := hb.le (by omega) (by omega)
    have h2 := Function.monotone_iterate_of_id_le (f := gF b d) (fun u => le_gF b d u) hc y
    exact h1.trans_le h2

/-- Iterates of `F_d` are strictly monotone above `d - 1`. -/
lemma gF_iterate_lt (hb : b.Mono) (d j : ℕ) {x y : ℕ} (hx : d ≤ x + 1) (hxy : x < y) :
    (gF b d)^[j] x < (gF b d)^[j] y :=
  iterate_lt_iterate (a := d - 1) (le_gF b d)
    (fun _ _ hu huv => gF_lt_gF hb d (by omega) huv) j (by omega) hxy

/-- **(L1)** `n + b_{n+2-k}^k ≤ F_k(n)` for `k ≤ n + 1`. -/
theorem add_pow_le_gF (hb : b.Mono) : ∀ k n, k ≤ n + 1 → n + b (n + 2 - k) ^ k ≤ gF b k n
  | 0, n, _ => by simp
  | k + 1, n, hk => by
    rw [gF_succ, show n + 2 - (k + 1) = n + 1 - k by omega]
    set B := b (n + 2 - k)
    -- `n + j · B^k ≤ F_k^j(n)`
    have key : ∀ j, n + j * B ^ k ≤ (gF b k)^[j] n := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        set u := (gF b k)^[j] n
        have hnu : n ≤ u := by
          have := Function.id_le_iterate_of_id_le (le_gF b k) j n
          simpa using this
        have h1 := add_pow_le_gF hb k u (by omega)
        have h2 : B ≤ b (u + 2 - k) := hb.le (by omega) (by omega)
        have h3 := Nat.pow_le_pow_left h2 k
        rw [Nat.succ_mul]
        omega
    set c := b (n + 1 - k)
    have hcB : c ≤ B := hb.le (by omega) (by omega)
    have h4 : c ^ (k + 1) ≤ c * B ^ k := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcB k)
    have := key c
    omega

/-! ### Polynomial bases grow like Ackermann -/

/-- **(IL)** Iterating `g` against a function `F` monotone above `σ`, given
`g(x)^p + σ ≤ F(x^p + σ)`. -/
lemma iterate_pow_le {F g : ℕ → ℕ} {p σ : ℕ} (hF : ∀ x y, σ ≤ x → x ≤ y → F x ≤ F y)
    (h : ∀ x, g x ^ p + σ ≤ F (x ^ p + σ)) :
    ∀ j {y m}, y ^ p + σ ≤ m → (g^[j] y) ^ p + σ ≤ F^[j] m
  | 0, _, _, hm => hm
  | j + 1, y, m, hm => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hF _ _ (by omega) (iterate_pow_le hF h j hm))

/-- `x + j ≤ A_d^j(x)`. -/
lemma add_le_ack_iterate (d : ℕ) : ∀ j x, x + j ≤ (ack d)^[j] x
  | 0, _ => le_rfl
  | j + 1, x => by
    rw [Function.iterate_succ_apply']
    have := add_le_ack_iterate d j x
    have := lt_ack_right d ((ack d)^[j] x)
    omega

/-- `A_{d+1}(k) ≤ A_d^c(k)` for `c ≥ k + 1` and `c ≥ 2`. -/
lemma ack_succ_le_iterate (d k c : ℕ) (hk : k + 1 ≤ c) (h2 : 2 ≤ c) :
    ack (d + 1) k ≤ (ack d)^[c] k := by
  obtain ⟨r, rfl⟩ : ∃ r, c = k + 1 + r := ⟨c - (k + 1), by omega⟩
  rw [ack_succ_eq_iterate, Function.iterate_add_apply (ack d) (k + 1) r]
  have := add_le_ack_iterate d r k
  exact (ack_mono_right d).iterate (k + 1) (by omega)

/-- From `j ≤ b_j^p` at `j = k^p + 1`: `k + 1 ≤ b_{k^p+1}`. -/
lemma succ_le_of_pow {p : ℕ} (hbp : ∀ j, 1 ≤ j → j ≤ b j ^ p) (k : ℕ) :
    k + 1 ≤ b (k ^ p + 1) := by
  by_contra h
  have h1 := Nat.pow_le_pow_left (show b (k ^ p + 1) ≤ k by omega) p
  have h2 := hbp (k ^ p + 1) (by omega)
  omega

/-- **Polynomial bases grow like Ackermann.** If `p ≥ 1` and `j ≤ b_j^p` for `j ≥ 1`, then
`A(d,k)^p + (p + d - 1) ≤ F_{p+d}(k^p + (p + d - 1))`. -/
theorem ack_pow_le_gF (hb : b.Mono) {p : ℕ} (hp : 1 ≤ p)
    (hbp : ∀ j, 1 ≤ j → j ≤ b j ^ p) :
    ∀ d k, ack d k ^ p + (p + d - 1) ≤ gF b (p + d) (k ^ p + (p + d - 1))
  | 0, k => by
    simp only [Nat.add_zero]
    have h1 := add_pow_le_gF hb p (k ^ p + (p - 1)) (by omega)
    rw [show k ^ p + (p - 1) + 2 - p = k ^ p + 1 by omega] at h1
    have h2 := Nat.pow_le_pow_left (succ_le_of_pow hbp k) p
    rw [ack_zero]
    omega
  | d + 1, k => by
    have ih := ack_pow_le_gF hb hp hbp d
    set σ := p + d - 1 with hσ
    rw [show p + (d + 1) = p + d + 1 by omega, gF_succ,
      show p + d + 1 - 1 = σ + 1 by omega,
      show k ^ p + (σ + 1) + 1 - (p + d) = k ^ p + 1 by omega]
    set c := b (k ^ p + 1)
    have hc1 : k + 1 ≤ c := succ_le_of_pow hbp k
    have hc2 : 2 ≤ c := b.two_le _ (by omega)
    -- strict monotonicity in the starting point
    have hs := gF_iterate_lt hb (p + d) c (x := k ^ p + σ) (y := k ^ p + (σ + 1))
      (by omega) (by omega)
    -- (IL) with `g = A_d`
    have hF : ∀ x y, σ ≤ x → x ≤ y → gF b (p + d) x ≤ gF b (p + d) y := by
      intro x y hx hxy
      rcases hxy.lt_or_eq with hxy | rfl
      · exact (gF_lt_gF hb (p + d) (by omega) hxy).le
      · exact le_rfl
    have hIL := iterate_pow_le hF ih c (y := k) (m := k ^ p + σ) le_rfl
    have hA := Nat.pow_le_pow_left (ack_succ_le_iterate d k c hc1 hc2) p
    omega

/-! ### No primitive recursive bound for polynomial bases -/

/-- **Polynomial bases are not tame:** if `p ≥ 1` and `j ≤ b_j^p` for `j ≥ 1`, no primitive
recursive function of the starting horizon bounds the Goodstein lengths. -/
theorem not_exists_primrec_bound_of_pow (hb : b.Mono) {p : ℕ} (hp : 1 ≤ p)
    (hbp : ∀ j, 1 ≤ j → j ≤ b j ^ p) :
    ¬ ∃ g, Nat.Primrec g ∧ ∀ x : HB b, goodsteinLength hb x ≤ g x.n := by
  rintro ⟨g, hg, hbound⟩
  -- the starting horizon `N(d) = d^p + (p + d - 1)`
  set N : ℕ → ℕ := fun d => d ^ p + (p + d - 1) with hN
  have hNp : Primrec N := by
    have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    exact Primrec.nat_add.comp (hpow.comp Primrec.id (Primrec.const p))
      (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.const p) Primrec.id)
        (Primrec.const 1))
  have hh : Nat.Primrec fun d => g (N d) + N d := by
    rw [← Primrec.nat_iff] at hg ⊢
    exact Primrec.nat_add.comp (hg.comp hNp) hNp
  obtain ⟨m, hm⟩ := exists_lt_ack_of_nat_primrec hh
  set d := max m 2
  have hd2 : 2 ≤ d := le_max_right _ _
  -- the unit shape of degree `p + d` is representable in horizon `N(d)`
  have hdp : 2 ^ p ≤ d ^ p := Nat.pow_le_pow_left hd2 p
  have h2p : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
  have hlt : p + d < N d := by simp only [hN]; omega
  have hL := goodsteinLength_unit hb hlt
  have hB := ack_pow_le_gF hb hp hbp d d
  have hself := Nat.le_self_pow (show p ≠ 0 by omega) (ack d d)
  have hg' := hbound (HB.unit b hlt)
  have hn : (HB.unit b hlt).n = N d := rfl
  rw [hn] at hg'
  have h1 := hm d
  have h2 : ack m d ≤ ack d d := ack_mono_left d (le_max_left _ _)
  simp only [hN] at hL hg' h1
  omega

/-! ### Example: square-root bases -/

/-- The square-root base sequence `b_j = ⌊√j⌋ + 2`. -/
def Basis.sqrt : Basis := ⟨fun j => Nat.sqrt j + 2, fun _ _ => by omega⟩

@[simp] lemma Basis.sqrt_apply (j : ℕ) : Basis.sqrt j = Nat.sqrt j + 2 := rfl

lemma Basis.sqrt_mono : Basis.sqrt.Mono := fun j _ => by
  simp only [Basis.sqrt_apply]
  have := Nat.sqrt_le_sqrt (show j ≤ j + 1 by omega)
  omega

/-- `j ≤ b_j^2` for the square-root bases. -/
lemma Basis.sqrt_le_sq (j : ℕ) : j ≤ Basis.sqrt j ^ 2 := by
  simp only [Basis.sqrt_apply]
  have := Nat.lt_succ_sqrt j
  simp only [Nat.succ_eq_add_one] at this
  nlinarith

/-- **Square-root bases are not tame:** no primitive recursive function of the starting horizon
bounds the Goodstein lengths of `b_j = ⌊√j⌋ + 2`. Compare `exists_primrec_bound_log2`. -/
theorem not_exists_primrec_bound_sqrt :
    ¬ ∃ g, Nat.Primrec g ∧ ∀ x : HB Basis.sqrt, goodsteinLength Basis.sqrt_mono x ≤ g x.n :=
  not_exists_primrec_bound_of_pow Basis.sqrt_mono (p := 2) (by omega)
    fun j _ => Basis.sqrt_le_sq j

end Horimetrik.Basen
