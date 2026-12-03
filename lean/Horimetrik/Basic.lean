/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Mathlib

/-!
# Horimetrik — basic notions

Definitions from *Horimetrik — Zahlen mit Horizont* (spec `HORIMETRIK_0_1.md`,
paper §2, register `REGISTER.md`, IDs D1–D4).

A structure polynomial `P = ∑ c_d X^{\underline d}` is represented by its coefficient
sequence `c : ℕ →₀ ℕ` in the basis of falling factorials (register D3). Its value at a
natural number `x` is `ev c x = ∑ c_d · x^{\underline d}`, where `x^{\underline d}` is
Mathlib's `Nat.descFactorial x d`.

The complete Hori space `ℋ = {(n, P) | P ∈ 𝒮, n ≥ σ(P)}` (register D4) is the type `Hori`.
-/

namespace Horimetrik

/-- Structure polynomials: finitely supported coefficient sequences in the basis of
falling factorials `X^{\underline d}`, with coefficients in `ℕ` (register D3, the positive
structure semiring `𝒮`). -/
abbrev Struk := ℕ →₀ ℕ

/-- Evaluation of a structure polynomial: `P(x) = ∑_d c_d · x^{\underline d}`. -/
def ev (c : Struk) (x : ℕ) : ℕ := c.sum fun d k => k * x.descFactorial d

/-- The structure horizon `σ(P) = max_{c_d > 0} (d + c_d)`, with `σ(0) = 0` (register D4). -/
def sigma (c : Struk) : ℕ := c.support.sup fun d => d + c d

/-- An element `(n, P)` of the complete Hori space `ℋ`: a horizon `n` and a structure
polynomial `P` that is representable in `H_n`, i.e. `σ(P) ≤ n` (register D4, S4). -/
@[ext] structure Hori where
  /-- the horizon -/
  n : ℕ
  /-- the structure polynomial (coefficients in the falling-factorial basis) -/
  c : Struk
  /-- representability: `σ(P) ≤ n` -/
  valid : sigma c ≤ n

/-- The value of a Hori number: `V_n(a) = P_a(n+1)` (evaluation theorem, register S2). -/
def Hori.val (h : Hori) : ℕ := ev h.c (h.n + 1)

/-! ### Finite horizons (register D1–D3)

In Lean, position `i` (1-based in the book) is the index `i : Fin n` with `i.val = i - 1`,
and the digit bound `a_i ≤ i` becomes `a i : Fin (i.val + 2)`. -/

/-- The finite horizon `H_n` (register D1). Index `i : Fin n` is position `i.val + 1`;
its digit lies in `{0, …, i.val + 1}`. -/
abbrev H (n : ℕ) := (i : Fin n) → Fin (i.val + 2)

/-- The value map `V_n(a) = ∑_i a_i · (n+1)!/(i+1)!` (register D2, spec Def. 1.2). -/
def V (n : ℕ) (a : H n) : ℕ :=
  ∑ i : Fin n, (a i : ℕ) * ((n + 1).factorial / (i.val + 2).factorial)

/-- The structure polynomial `P_a = ∑_{d=0}^{n-1} a_{n-d} X^{\underline d}` (register D3,
spec Def. 2.2): the digit at position `i` (1-based) is the coefficient of
`X^{\underline{n-i}}`. -/
noncomputable def P (n : ℕ) (a : H n) : Struk :=
  ∑ i : Fin n, Finsupp.single (n - 1 - i.val) (a i : ℕ)

/-! ### Evaluation -/

@[simp] lemma ev_zero (x : ℕ) : ev 0 x = 0 := by simp [ev]

lemma ev_add (c c' : Struk) (x : ℕ) : ev (c + c') x = ev c x + ev c' x := by
  unfold ev
  rw [Finsupp.sum_add_index'] <;> intros <;> ring

@[simp] lemma ev_single (d k x : ℕ) : ev (Finsupp.single d k) x = k * x.descFactorial d := by
  simp [ev]

lemma ev_smul (m : ℕ) (c : Struk) (x : ℕ) : ev (m • c) x = m * ev c x := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, ev_add, ih]; ring

/-! ### The structure horizon -/

lemma sigma_le_iff {c : Struk} {n : ℕ} : sigma c ≤ n ↔ ∀ d, c d ≠ 0 → d + c d ≤ n := by
  simp [sigma, Finset.sup_le_iff, Finsupp.mem_support_iff]

lemma le_sigma {c : Struk} {d : ℕ} (h : c d ≠ 0) : d + c d ≤ sigma c :=
  sigma_le_iff.mp le_rfl d h

@[simp] lemma sigma_zero : sigma 0 = 0 := by simp [sigma]

lemma sigma_single {d k : ℕ} (hk : k ≠ 0) : sigma (Finsupp.single d k) = d + k := by
  simp [sigma, Finsupp.support_single _ hk]

lemma eq_zero_of_sigma_le_zero {c : Struk} (h : sigma c ≤ 0) : c = 0 := by
  ext d
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hd
  have := sigma_le_iff.mp h d hd
  omega

/-- Every coefficient position `d` with `c_d > 0` lies below `σ(P)`. -/
lemma support_subset_range (c : Struk) : c.support ⊆ Finset.range (sigma c) := by
  intro d hd
  have hd' : c d ≠ 0 := Finsupp.mem_support_iff.mp hd
  have := le_sigma hd'
  rw [Finset.mem_range]
  omega

lemma ev_eq_sum_range (c : Struk) {N : ℕ} (h : c.support ⊆ Finset.range N) (x : ℕ) :
    ev c x = ∑ d ∈ Finset.range N, c d * x.descFactorial d :=
  Finsupp.sum_of_support_subset c h _ (by simp)

/-! ### Peeling off the lowest digit

`P(x+1) = c_0 + (x+1) · (tail P)(x)` — the polynomial form of the recursion
`V_n(a) = (n+1) V_{n-1}(a_1, …, a_{n-1}) + a_n` from the proof of register S1. -/

/-- The shifted coefficient sequence `(tail c)_d = c_{d+1}`. -/
noncomputable def tail (c : Struk) : Struk :=
  Finsupp.comapDomain (· + 1) c (fun _ _ _ _ h => by simpa using h)

@[simp] lemma tail_apply (c : Struk) (d : ℕ) : tail c d = c (d + 1) :=
  Finsupp.comapDomain_apply _ _ _ _

lemma ev_succ (c : Struk) (x : ℕ) : ev c (x + 1) = c 0 + (x + 1) * ev (tail c) x := by
  have h1 : c.support ⊆ Finset.range (sigma c + 1) :=
    (support_subset_range c).trans (Finset.range_mono (Nat.le_succ _))
  have h2 : (tail c).support ⊆ Finset.range (sigma c) := by
    intro d hd
    have hd' : c (d + 1) ≠ 0 := by simpa using Finsupp.mem_support_iff.mp hd
    have := le_sigma hd'
    rw [Finset.mem_range]
    omega
  rw [ev_eq_sum_range c h1, Finset.sum_range_succ', ev_eq_sum_range (tail c) h2,
    Finset.mul_sum]
  simp only [tail_apply, Nat.succ_descFactorial_succ, Nat.descFactorial_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun d _ => by ring

lemma coeff_zero_le_of_sigma_le {c : Struk} {n : ℕ} (h : sigma c ≤ n) : c 0 ≤ n := by
  by_cases h0 : c 0 = 0
  · omega
  · have := sigma_le_iff.mp h 0 h0
    omega

lemma sigma_tail_le {c : Struk} {n : ℕ} (h : sigma c ≤ n + 1) : sigma (tail c) ≤ n := by
  rw [sigma_le_iff] at h ⊢
  intro d hd
  have := h (d + 1) (by simpa using hd)
  simp only [tail_apply]
  omega

lemma eq_of_coeff_zero_of_tail {c c' : Struk} (h0 : c 0 = c' 0) (ht : tail c = tail c') :
    c = c' := by
  ext d
  cases d with
  | zero => exact h0
  | succ d => simpa using congrArg (· d) ht

/-- Division with remainder by `k`. -/
lemma digit_unique {k a b v w : ℕ} (ha : a < k) (hb : b < k)
    (h : a + k * v = b + k * w) : a = b ∧ v = w := by
  have hk : 0 < k := by omega
  have h1 := congrArg (· % k) h
  have h2 := congrArg (· / k) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    zero_add] at h2
  exact ⟨h1, h2⟩

/-- **Uniqueness of the Hori representation** (the injectivity half of register S1, in
polynomial form): two structure polynomials representable in `H_n` with the same value
`P(n+1)` are equal. -/
theorem eq_of_ev_eq {n : ℕ} {c c' : Struk} (hc : sigma c ≤ n) (hc' : sigma c' ≤ n)
    (h : ev c (n + 1) = ev c' (n + 1)) : c = c' := by
  induction n generalizing c c' with
  | zero => rw [eq_zero_of_sigma_le_zero hc, eq_zero_of_sigma_le_zero hc']
  | succ n ih =>
    rw [ev_succ, ev_succ c'] at h
    obtain ⟨h0, ht⟩ := digit_unique (Nat.lt_succ_of_le (coeff_zero_le_of_sigma_le hc))
      (Nat.lt_succ_of_le (coeff_zero_le_of_sigma_le hc')) h
    exact eq_of_coeff_zero_of_tail h0 (ih (sigma_tail_le hc) (sigma_tail_le hc') ht)

/-- Structure polynomials are determined by their values on `ℕ`. Hence "the result
polynomial is the product of the operand polynomials" may be stated pointwise. -/
theorem ev_injective {c c' : Struk} (h : ∀ x, ev c x = ev c' x) : c = c' :=
  eq_of_ev_eq (n := max (sigma c) (sigma c')) (le_max_left _ _) (le_max_right _ _) (h _)

/-- Values representable in `H_n` lie below `(n+1)!` (the range half of register S1). -/
theorem ev_lt_of_sigma_le {n : ℕ} {c : Struk} (h : sigma c ≤ n) :
    ev c (n + 1) < (n + 1).factorial := by
  induction n generalizing c with
  | zero => simp [eq_zero_of_sigma_le_zero h]
  | succ n ih =>
    rw [ev_succ]
    have h0 := coeff_zero_le_of_sigma_le h
    have ht := ih (sigma_tail_le h)
    calc c 0 + (n + 1 + 1) * ev (tail c) (n + 1)
        < (n + 1 + 1) + (n + 1 + 1) * ev (tail c) (n + 1) := by omega
      _ = (n + 1 + 1) * (ev (tail c) (n + 1) + 1) := by ring
      _ ≤ (n + 1 + 1) * (n + 1).factorial := Nat.mul_le_mul_left _ ht
      _ = (n + 1 + 1).factorial := (Nat.factorial_succ (n + 1)).symm

/-- Every `(n, P) ∈ ℋ` has value `< (n+1)!`. -/
theorem Hori.val_lt (h : Hori) : h.val < (h.n + 1).factorial :=
  ev_lt_of_sigma_le h.valid

/-! ### σ-monotonicity and the one-point principle -/

/-- **Register S15:** `σ(P + Q) ≥ max(σ(P), σ(Q))`. -/
theorem sigma_le_sigma_add_left (c c' : Struk) : sigma c ≤ sigma (c + c') := by
  rw [sigma_le_iff]
  intro d hd
  have h : (c + c') d ≠ 0 := by simp only [Finsupp.coe_add, Pi.add_apply]; omega
  have := le_sigma h
  simp only [Finsupp.coe_add, Pi.add_apply] at this
  omega

theorem sigma_le_sigma_add_right (c c' : Struk) : sigma c' ≤ sigma (c + c') := by
  rw [add_comm]; exact sigma_le_sigma_add_left c' c

/-- `σ(k · P) ≥ k` for `P ≠ 0`: the digit bound forces large coefficients into large
horizons. -/
lemma le_sigma_nsmul {c : Struk} (hc : c ≠ 0) (k : ℕ) : k ≤ sigma (k • c) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  obtain ⟨d, hd⟩ := Finsupp.ne_iff.mp hc
  have hd' : c d ≠ 0 := by simpa using hd
  have hkd : (k • c) d ≠ 0 := by simp [hd', hk.ne']
  have h1 := le_sigma hkd
  have h2 : k ≤ (k • c) d := by
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd')
  omega

/-- **One-point principle** (register S45). If `k · A` is representable in `H_T` and
`A(T+1) = k` with `k ≥ 1`, then `A` is the constant `k`.

Because `σ(k·A) ≥ max(k, σ(A))`, both `A` and the constant `k` are representable in `H_T`,
and uniqueness of the Hori representation (`eq_of_ev_eq`) decides at the single point
`T+1`. This replaces the book's argument that drives horizons to infinity. -/
theorem const_of_one_point {A : Struk} {k T : ℕ} (hk : k ≠ 0)
    (hv : sigma (k • A) ≤ T) (he : ev A (T + 1) = k) : A = Finsupp.single 0 k := by
  have hA : A ≠ 0 := by rintro rfl; simp at he; exact hk he.symm
  have h1 : sigma A ≤ T := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [succ_nsmul] at hv
    exact (sigma_le_sigma_add_right _ _).trans hv
  have h2 : sigma (Finsupp.single 0 k) ≤ T := by
    rw [sigma_single hk]; have := le_sigma_nsmul hA k; omega
  exact eq_of_ev_eq h1 h2 (by simp [he])

/-! ### Two special elements -/

/-- `u = (1, 1)`: horizon 1, structure polynomial `1`, value 1 — the one in its smallest
home. -/
noncomputable def Hori.u : Hori := ⟨1, Finsupp.single 0 1, (sigma_single one_ne_zero).le⟩

/-- `g = (2, X)`: horizon 2, structure polynomial `X`, value 3. -/
noncomputable def Hori.g : Hori :=
  ⟨2, Finsupp.single 1 1, by rw [sigma_single one_ne_zero]; rfl⟩

@[simp] lemma Hori.u_n : Hori.u.n = 1 := rfl
@[simp] lemma Hori.u_c : Hori.u.c = Finsupp.single 0 1 := rfl
@[simp] lemma Hori.g_n : Hori.g.n = 2 := rfl
@[simp] lemma Hori.g_c : Hori.g.c = Finsupp.single 1 1 := rfl
@[simp] lemma Hori.u_val : Hori.u.val = 1 := by simp [Hori.val]
@[simp] lemma Hori.g_val : Hori.g.val = 3 := by simp [Hori.val]

end Horimetrik
