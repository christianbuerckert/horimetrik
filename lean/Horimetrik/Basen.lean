/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Trilogie

/-!
# Horimetrik for general base sequences (`basen.md`, register S48)

A *base sequence* `b = (b_1, b_2, …)` with `b_j ≥ 2` defines the mixed-radix horizons
`H_n^b = {(a_1, …, a_n) : a_i < b_i}`. As in the factorial system, an element is stored by
its shape `c_d = a_{n-d}` (distance from the right end). The coefficient `c_d` has the weight
`W_n(d) = b_n · b_{n-1} ⋯ b_{n-d+1}`, the value is `V_n = ∑_d c_d · W_n(d)`, and the horizon
has `B_n = b_1 ⋯ b_n` elements. The factorial system of the book is `b_j = j + 1`
(`Basis.fak`); `equivHori` identifies its Hori space with the book's `ℋ`, values included.

Results:
* uniqueness of the representation and `V_n < B_n` (`eq_of_evb_eq`, `evb_lt_size`);
* point 1 of the main-theorem proposal S48, for **every** base sequence:
  - there is no fraction-carried `⊕` (`not_exists_fracCarriedAdd`);
  - structure-carried `⊕` with value-carried `⊗` already fails on two instances, one of
    left and one of right distributivity (`side_fidelity_B_two_instances`), so it is never
    distributive on both sides (`side_fidelity_B_noncomm`);
  - structure-carried `⊕` with fraction-carried `⊗` is never left-distributive
    (`side_fidelity_struct_frac`).

The theorems quantify over all operations with the given carrying property, i.e. over every
choice of horizon rules, as in `Horimetrik.Seitentreue`. Where no structure-carried `⊕`
exists at all (bounded bases, e.g. the decimal system), or no fraction-carried `⊗` (some prime
divides only finitely many `b_j`), the statements hold vacuously.
-/

namespace Horimetrik.Basen

/-- A base sequence: `b_j ≥ 2` for `j ≥ 1`. The value `b_0` is never used on representable
shapes. -/
structure Basis where
  /-- the bases `b_j` -/
  toFun : ℕ → ℕ
  /-- every base from `b_1` on is at least `2` -/
  two_le : ∀ j, 1 ≤ j → 2 ≤ toFun j

instance : CoeFun Basis (fun _ => ℕ → ℕ) := ⟨Basis.toFun⟩

/-- Weight of the shape coefficient `d` in horizon `n`:
`W_n(d) = b_n · b_{n-1} ⋯ b_{n-d+1}` (an empty product for `d = 0`). -/
def weight (b : Basis) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, d + 1 => b n * weight b (n - 1) d

/-- Size of the horizon `H_n^b`: `B_n = b_1 ⋯ b_n`. -/
def size (b : Basis) : ℕ → ℕ
  | 0 => 1
  | n + 1 => size b n * b (n + 1)

/-- Value of a shape in horizon `n`: `V_n = ∑_d c_d · W_n(d)`. -/
def evb (b : Basis) (n : ℕ) (c : Struk) : ℕ := c.sum fun d k => k * weight b n d

/-- Representable in `H_n^b`: `c_d = 0` for `d ≥ n` and `c_d < b_{n-d}` for `d < n`. -/
def Representable (b : Basis) (n : ℕ) (c : Struk) : Prop :=
  ∀ d, c d ≠ 0 → d < n ∧ c d < b (n - d)

/-- An element `(n, c)` of the Hori space `ℋ^b`. -/
@[ext] structure HB (b : Basis) where
  /-- the horizon -/
  n : ℕ
  /-- the shape -/
  c : Struk
  /-- representability in `H_n^b` -/
  valid : Representable b n c

variable {b : Basis}

/-! ### Weights and horizon sizes -/

@[simp] lemma weight_zero (n : ℕ) : weight b n 0 = 1 := rfl

lemma weight_succ (n d : ℕ) : weight b n (d + 1) = b n * weight b (n - 1) d := rfl

@[simp] lemma weight_one (n : ℕ) : weight b n 1 = b n := by
  rw [weight_succ, weight_zero, mul_one]

lemma weight_pos {n d : ℕ} (h : d ≤ n) : 0 < weight b n d := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [weight_succ]
    exact Nat.mul_pos (by have := b.two_le n (by omega); omega) (ih (by omega))

@[simp] lemma size_zero : size b 0 = 1 := rfl

lemma size_succ (n : ℕ) : size b (n + 1) = size b n * b (n + 1) := rfl

@[simp] lemma size_one : size b 1 = b 1 := by
  rw [size_succ, size_zero, one_mul]

lemma size_pos (n : ℕ) : 0 < size b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [size_succ]
    exact Nat.mul_pos ih (by have := b.two_le (n + 1) (by omega); omega)

/-- `B_{N+k} = B_N · W_{N+k}(k)`. -/
lemma size_add_weight (N k : ℕ) : size b (N + k) = size b N * weight b (N + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, size_succ, ih, weight_succ, Nat.add_sub_cancel]
    ring

lemma size_mono {N T : ℕ} (h : N ≤ T) : size b N ≤ size b T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [size_add_weight]
  exact Nat.le_mul_of_pos_right _ (weight_pos (by omega))

/-! ### Evaluation -/

@[simp] lemma evb_zero (n : ℕ) : evb b n 0 = 0 := by simp [evb]

lemma evb_add (n : ℕ) (c c' : Struk) : evb b n (c + c') = evb b n c + evb b n c' := by
  unfold evb
  rw [Finsupp.sum_add_index'] <;> intros <;> ring

@[simp] lemma evb_single (n d k : ℕ) : evb b n (Finsupp.single d k) = k * weight b n d := by
  simp [evb]

lemma evb_smul (n m : ℕ) (c : Struk) : evb b n (m • c) = m * evb b n c := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, evb_add, ih]; ring

lemma support_subset_range_sup (c : Struk) :
    c.support ⊆ Finset.range (c.support.sup id + 1) := fun _ hd =>
  Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hd))

lemma evb_eq_sum_range (n : ℕ) (c : Struk) {N : ℕ} (h : c.support ⊆ Finset.range N) :
    evb b n c = ∑ d ∈ Finset.range N, c d * weight b n d :=
  Finsupp.sum_of_support_subset c h _ (by simp)

/-- Peeling off the last digit: `V_{n+1}(c) = c_0 + b_{n+1} · V_n(tail c)`. -/
lemma evb_succ (n : ℕ) (c : Struk) :
    evb b (n + 1) c = c 0 + b (n + 1) * evb b n (tail c) := by
  have h1 : c.support ⊆ Finset.range (c.support.sup id + 1 + 1) :=
    (support_subset_range_sup c).trans (Finset.range_mono (Nat.le_succ _))
  have h2 : (tail c).support ⊆ Finset.range (c.support.sup id + 1) := by
    intro d hd
    have hd' : d + 1 ∈ c.support := by simpa using hd
    have := support_subset_range_sup c hd'
    rw [Finset.mem_range] at this ⊢
    omega
  rw [evb_eq_sum_range (n + 1) c h1, Finset.sum_range_succ',
    evb_eq_sum_range n (tail c) h2, Finset.mul_sum]
  simp only [tail_apply, weight_succ, weight_zero, Nat.add_sub_cancel, mul_one]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring

/-! ### Representability and uniqueness -/

lemma representable_single {n d k : ℕ} (hd : d < n) (hk : k < b (n - d)) :
    Representable b n (Finsupp.single d k) := by
  intro e he
  rw [Finsupp.single_apply] at he ⊢
  split_ifs at he ⊢ with h
  · subst h; exact ⟨hd, hk⟩
  · exact absurd rfl he

lemma representable_zero {c : Struk} (h : Representable b 0 c) : c = 0 := by
  ext d
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hd
  exact absurd (h d hd).1 (Nat.not_lt_zero d)

lemma representable_tail {n : ℕ} {c : Struk} (h : Representable b (n + 1) c) :
    Representable b n (tail c) := by
  intro d hd
  rw [tail_apply] at hd ⊢
  have := h (d + 1) hd
  rw [show n + 1 - (d + 1) = n - d by omega] at this
  exact ⟨by omega, this.2⟩

lemma coeff_zero_lt {n : ℕ} {c : Struk} (h : Representable b (n + 1) c) :
    c 0 < b (n + 1) := by
  by_cases h0 : c 0 = 0
  · rw [h0]; have := b.two_le (n + 1) (by omega); omega
  · simpa using (h 0 h0).2

/-- Values representable in `H_n^b` lie below `B_n`. -/
theorem evb_lt_size {n : ℕ} {c : Struk} (h : Representable b n c) : evb b n c < size b n := by
  induction n generalizing c with
  | zero => simp [representable_zero h]
  | succ n ih =>
    rw [evb_succ, size_succ]
    have h0 := coeff_zero_lt h
    have ht := ih (representable_tail h)
    calc c 0 + b (n + 1) * evb b n (tail c)
        < b (n + 1) + b (n + 1) * evb b n (tail c) := by omega
      _ = b (n + 1) * (evb b n (tail c) + 1) := by ring
      _ ≤ b (n + 1) * size b n := Nat.mul_le_mul_left _ ht
      _ = size b n * b (n + 1) := mul_comm _ _

/-- **Uniqueness of the representation** in every mixed-radix system: two shapes that are
representable in `H_n^b` and have the same value are equal. -/
theorem eq_of_evb_eq {n : ℕ} {c c' : Struk} (hc : Representable b n c)
    (hc' : Representable b n c') (h : evb b n c = evb b n c') : c = c' := by
  induction n generalizing c c' with
  | zero => rw [representable_zero hc, representable_zero hc']
  | succ n ih =>
    rw [evb_succ, evb_succ n c'] at h
    obtain ⟨h0, ht⟩ := digit_unique (coeff_zero_lt hc) (coeff_zero_lt hc') h
    exact eq_of_coeff_zero_of_tail h0 (ih (representable_tail hc) (representable_tail hc') ht)

/-! ### Value, fraction, carrying properties -/

/-- The value `V_n(c)`. -/
def HB.val (x : HB b) : ℕ := evb b x.n x.c

/-- The fraction coordinate `F = V_n / B_n ∈ [0, 1)` (Cantor series). -/
def HB.frac (x : HB b) : ℚ := (x.val : ℚ) / (size b x.n : ℚ)

lemma HB.val_lt (x : HB b) : x.val < size b x.n := evb_lt_size x.valid

lemma HB.frac_lt_one (x : HB b) : x.frac < 1 := by
  unfold HB.frac
  have hpos : (0 : ℚ) < (size b x.n : ℚ) := by exact_mod_cast size_pos (b := b) x.n
  rw [div_lt_one hpos]
  exact_mod_cast x.val_lt

/-- A fraction-carried product, cleared of denominators. -/
lemma HB.val_mul_size_of_frac_eq {x y z : HB b} (h : z.frac = x.frac * y.frac) :
    z.val * (size b x.n * size b y.n) = x.val * y.val * size b z.n := by
  unfold HB.frac at h
  have hx : (size b x.n : ℚ) ≠ 0 := by exact_mod_cast (size_pos (b := b) x.n).ne'
  have hy : (size b y.n : ℚ) ≠ 0 := by exact_mod_cast (size_pos (b := b) y.n).ne'
  have hz : (size b z.n : ℚ) ≠ 0 := by exact_mod_cast (size_pos (b := b) z.n).ne'
  rw [div_mul_div_comm, div_eq_div_iff hz (mul_ne_zero hx hy)] at h
  exact_mod_cast h

/-- `⊗` is value-carried: `val(x ⊗ y) = val x · val y`. -/
def ValueCarriedMul (mul : HB b → HB b → HB b) : Prop :=
  ∀ x y, (mul x y).val = x.val * y.val

/-- `⊕` is structure-carried: the shapes add, the horizon is free. -/
def StructCarriedAdd (add : HB b → HB b → HB b) : Prop :=
  ∀ x y, (add x y).c = x.c + y.c

/-- `⊕` is fraction-carried: `F(x ⊕ y) = F(x) + F(y)`. -/
def FracCarriedAdd (add : HB b → HB b → HB b) : Prop :=
  ∀ x y, (add x y).frac = x.frac + y.frac

/-- `⊗` is fraction-carried: `F(x ⊗ y) = F(x) · F(y)`. -/
def FracCarriedMul (mul : HB b → HB b → HB b) : Prop :=
  ∀ x y, (mul x y).frac = x.frac * y.frac

/-- Left distributivity `x ⊗ (y ⊕ z) = (x ⊗ y) ⊕ (x ⊗ z)`. -/
def LeftDistrib (add mul : HB b → HB b → HB b) : Prop :=
  ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

/-- Right distributivity `(x ⊕ y) ⊗ z = (x ⊗ z) ⊕ (y ⊗ z)`. -/
def RightDistrib (add mul : HB b → HB b → HB b) : Prop :=
  ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

/-! ### Two special elements -/

/-- `u = (1; 1)`: horizon 1, shape `1`, value 1. -/
noncomputable def HB.u (b : Basis) : HB b :=
  ⟨1, Finsupp.single 0 1, representable_single (by norm_num)
    (by have := b.two_le 1 le_rfl; simp only [Nat.sub_zero]; omega)⟩

/-- `a = (2; c_0 = b_2 - 1, c_1 = 1)`, value `2 b_2 - 1`. Doubling it overflows the last
digit, so `a ⊕ a` must move to a horizon whose last base exceeds `b_2`. -/
noncomputable def HB.a (b : Basis) : HB b :=
  ⟨2, Finsupp.single 0 (b 2 - 1) + Finsupp.single 1 1, by
    intro d hd
    have h1 := b.two_le 1 le_rfl
    have h2 := b.two_le 2 (by norm_num)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hd ⊢
    rcases d with _ | _ | d
    · simp; omega
    · simp; omega
    · simp at hd⟩

@[simp] lemma HB.u_n : (HB.u b).n = 1 := rfl
@[simp] lemma HB.u_c : (HB.u b).c = Finsupp.single 0 1 := rfl
@[simp] lemma HB.u_val : (HB.u b).val = 1 := by simp [HB.val]
@[simp] lemma HB.a_n : (HB.a b).n = 2 := rfl
@[simp] lemma HB.a_c : (HB.a b).c = Finsupp.single 0 (b 2 - 1) + Finsupp.single 1 1 := rfl

lemma HB.a_val : (HB.a b).val = b 2 - 1 + b 2 := by
  simp only [HB.val, HB.a_c, HB.a_n, evb_add, evb_single, weight_zero, weight_one, mul_one,
    one_mul]

/-! ### Point 1 of the main theorem (S48) -/

/-- There is no fraction-carried addition, for any base sequence: the largest digit of `H_1`
has fraction `(b_1 - 1)/b_1 ≥ 1/2`, and its double would be `≥ 1`. -/
theorem not_exists_fracCarriedAdd : ¬ ∃ add : HB b → HB b → HB b, FracCarriedAdd add := by
  rintro ⟨add, hadd⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, b 1 = γ + 2 := ⟨b 1 - 2, by have := b.two_le 1 le_rfl; omega⟩
  let x : HB b := ⟨1, Finsupp.single 0 (γ + 1),
    representable_single (by norm_num) (by simp only [Nat.sub_zero]; omega)⟩
  have hx : x.frac = ((γ : ℚ) + 1) / ((γ : ℚ) + 2) := by
    simp only [HB.frac, HB.val, x, evb_single, weight_zero, mul_one, size_one, hγ]
    push_cast; ring
  have h := (add x x).frac_lt_one
  rw [hadd, hx, ← add_div, div_lt_one (by positivity)] at h
  have : (0 : ℚ) ≤ γ := by positivity
  linarith

/-- **Side fidelity (B) for every base sequence, from two instances:**
`u ⊗ (a ⊕ a) = (u ⊗ a) ⊕ (u ⊗ a) = (u ⊕ u) ⊗ a` forces `val(a ⊕ a) = 2 · val a`, i.e.
`2(b_2 - 1) + 2 b_N = 2(2 b_2 - 1)`, so `b_N = b_2`; but the digit `2(b_2 - 1)` needs
`b_N > 2 b_2 - 2 ≥ b_2`. -/
theorem side_fidelity_B_two_instances (add mul : HB b → HB b → HB b)
    (hadd : StructCarriedAdd add) (hmul : ValueCarriedMul mul) :
    ¬ (mul (HB.u b) (add (HB.a b) (HB.a b)) =
          add (mul (HB.u b) (HB.a b)) (mul (HB.u b) (HB.a b)) ∧
        mul (add (HB.u b) (HB.u b)) (HB.a b) =
          add (mul (HB.u b) (HB.a b)) (mul (HB.u b) (HB.a b))) := by
  rintro ⟨l, r⟩
  have h2 := b.two_le 2 (by norm_num)
  have hsc : (add (HB.a b) (HB.a b)).c = (HB.a b).c + (HB.a b).c := hadd _ _
  have hs0 : (add (HB.a b) (HB.a b)).c 0 = 2 * (b 2 - 1) := by
    rw [hsc, HB.a_c]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (0 : ℕ) ≠ 1 by norm_num)]
    omega
  have hv := (add (HB.a b) (HB.a b)).valid 0 (by rw [hs0]; omega)
  rw [hs0, Nat.sub_zero] at hv
  have hsv : (add (HB.a b) (HB.a b)).val =
      2 * (b 2 - 1 + b (add (HB.a b) (HB.a b)).n) := by
    rw [HB.val, hsc, evb_add, HB.a_c]
    simp only [evb_add, evb_single, weight_zero, weight_one, mul_one, one_mul]
    omega
  have hu2 : (add (HB.u b) (HB.u b)).val = 2 := by
    rw [HB.val, hadd]; simp [evb_add]
  have e1 : (mul (HB.u b) (add (HB.a b) (HB.a b))).val = (add (HB.a b) (HB.a b)).val := by
    rw [hmul, HB.u_val, one_mul]
  have e2 : (mul (HB.u b) (add (HB.a b) (HB.a b))).val = 2 * (HB.a b).val := by
    rw [l, ← r, hmul, hu2]
  rw [e1, hsv, HB.a_val] at e2
  omega

/-- Structure-carried `⊕` with value-carried `⊗` is never distributive on both sides, for any
base sequence. -/
theorem side_fidelity_B_noncomm (add mul : HB b → HB b → HB b)
    (hadd : StructCarriedAdd add) (hmul : ValueCarriedMul mul) :
    ¬ (LeftDistrib add mul ∧ RightDistrib add mul) := fun ⟨hld, hrd⟩ =>
  side_fidelity_B_two_instances add mul hadd hmul ⟨hld _ _ _, hrd _ _ _⟩

/-- The chain `e_0 = u`, `e_{m+1} = e_m ⊕ u`. -/
noncomputable def uChain (add : HB b → HB b → HB b) : ℕ → HB b
  | 0 => HB.u b
  | m + 1 => add (uChain add m) (HB.u b)

/-- **Structure-carried `⊕` with fraction-carried `⊗` is never left-distributive**, for any
base sequence. Uses the `b_1 - 1` instances `u ⊗ (e_m ⊕ u) = (u ⊗ e_m) ⊕ (u ⊗ u)`, which give
`u ⊗ e = b_1 · A` with `A` the shape of `u ⊗ u` and `e` the shape `b_1`, in horizons `T`
and `N`. The fraction law reads `b_1 · A(T) · B_N = B_T`. For `T ≤ N` this contradicts
`B_T ≤ B_N`; for `T = N + k` it forces `b_1 · A` to represent the weight `W_T(k)`, whose only
representation has the digit `1`. -/
theorem side_fidelity_struct_frac (add mul : HB b → HB b → HB b)
    (hadd : StructCarriedAdd add) (hmul : FracCarriedMul mul) : ¬ LeftDistrib add mul := by
  intro hld
  have hchain_c : ∀ m, (uChain add m).c = Finsupp.single 0 (m + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [uChain, hadd, ih, HB.u_c, ← Finsupp.single_add]
  obtain ⟨A, hA⟩ : ∃ A, (mul (HB.u b) (HB.u b)).c = A := ⟨_, rfl⟩
  have hmul_c : ∀ m, (mul (HB.u b) (uChain add m)).c = (m + 1) • A := by
    intro m
    induction m with
    | zero => rw [uChain, hA, zero_add, one_smul]
    | succ m ih => rw [uChain, hld, hadd, ih, hA, succ_nsmul _ (m + 1)]
  obtain ⟨γ, hγ⟩ : ∃ γ, b 1 = γ + 2 := ⟨b 1 - 2, by have := b.two_le 1 le_rfl; omega⟩
  -- `e = e_{b_1 - 1}`: shape `b_1`, value `b_1`, horizon `N` with `b_1 < b_N`
  have hNv := (uChain add (γ + 1)).valid 0 (by rw [hchain_c]; simp)
  rw [hchain_c, Finsupp.single_eq_same, Nat.sub_zero] at hNv
  have hev : (uChain add (γ + 1)).val = γ + 1 + 1 := by
    rw [HB.val, hchain_c, evb_single, weight_zero, mul_one]
  -- `G = u ⊗ e`: shape `b_1 · A`, horizon `T`
  have hvalid := (mul (HB.u b) (uChain add (γ + 1))).valid
  rw [hmul_c] at hvalid
  have hGv : (mul (HB.u b) (uChain add (γ + 1))).val =
      (γ + 1 + 1) * evb b (mul (HB.u b) (uChain add (γ + 1))).n A := by
    rw [HB.val, hmul_c, evb_smul]
  have h := HB.val_mul_size_of_frac_eq (hmul (HB.u b) (uChain add (γ + 1)))
  rw [hGv, HB.u_val, HB.u_n, hev, size_one, hγ] at h
  generalize (mul (HB.u b) (uChain add (γ + 1))).n = T at h hvalid
  generalize (uChain add (γ + 1)).n = N at h hNv
  -- the fraction law: `b_1 · A(T) · B_N = B_T`
  have key : (γ + 1 + 1) * evb b T A * size b N = size b T := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < γ + 2 by omega)
    linarith
  have hpN := size_pos (b := b) N
  have hpT := size_pos (b := b) T
  by_cases hTN : T ≤ N
  · -- `T ≤ N`: then `B_T ≤ B_N`, but `b_1 · A(T) · B_N ≥ 2 B_N`
    have hmono := size_mono (b := b) hTN
    rcases Nat.eq_zero_or_pos (evb b T A) with h0 | h0
    · rw [h0, mul_zero, zero_mul] at key; omega
    · have h2 : 2 * 1 ≤ (γ + 1 + 1) * evb b T A := Nat.mul_le_mul (by omega) h0
      have h3 := Nat.mul_le_mul_right (size b N) h2
      omega
  · -- `T = N + k`, `k ≥ 1`: `b_1 · A(T) = W_T(k)`, the value of the shape `X^k`-digit `1`
    rw [not_le] at hTN
    obtain ⟨k, rfl⟩ : ∃ k, T = N + k := ⟨T - N, by omega⟩
    rw [size_add_weight] at key
    have hk : (γ + 1 + 1) * evb b (N + k) A = weight b (N + k) k := by
      apply Nat.eq_of_mul_eq_mul_left hpN
      linarith
    have hsing : Representable b (N + k) (Finsupp.single k 1) :=
      representable_single (by omega) (by rw [show N + k - k = N by omega]; omega)
    have heq : (γ + 1 + 1) • A = Finsupp.single k 1 :=
      eq_of_evb_eq hvalid hsing (by rw [evb_smul, evb_single, one_mul, hk])
    have hcoef := congrArg (· k) heq
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hcoef
    have := (mul_eq_one.mp hcoef).1
    omega

/-! ### The factorial system is the case `b_j = j + 1` -/

/-- The factorial system of the book: `b_j = j + 1`. -/
def Basis.fak : Basis := ⟨(· + 1), fun _ hj => by omega⟩

@[simp] lemma Basis.fak_apply (j : ℕ) : Basis.fak j = j + 1 := rfl

lemma weight_fak {n d : ℕ} (h : d ≤ n) : weight Basis.fak n d = (n + 1).descFactorial d := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [weight_succ, Basis.fak_apply, Nat.add_sub_cancel, ih (by omega),
      Nat.succ_descFactorial_succ]

lemma size_fak (n : ℕ) : size Basis.fak n = (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih => rw [size_succ, ih, Basis.fak_apply, Nat.factorial_succ (n + 1)]; ring

/-- Representability in the factorial system is the book's condition `σ(P) ≤ n`. -/
lemma representable_fak_iff {n : ℕ} {c : Struk} :
    Representable Basis.fak n c ↔ sigma c ≤ n := by
  rw [sigma_le_iff]
  refine forall_congr' fun d => imp_congr_right fun hd => ?_
  rw [Basis.fak_apply]
  constructor
  · intro h; omega
  · intro h; omega

lemma evb_fak {n : ℕ} {c : Struk} (h : Representable Basis.fak n c) :
    evb Basis.fak n c = ev c (n + 1) := by
  unfold evb ev
  refine Finsupp.sum_congr fun d hd => ?_
  rw [weight_fak (h d (Finsupp.mem_support_iff.mp hd)).1.le]

/-- The book's Hori space `ℋ` is `ℋ^b` for `b_j = j + 1`. -/
def equivHori : Hori ≃ HB Basis.fak where
  toFun x := ⟨x.n, x.c, representable_fak_iff.mpr x.valid⟩
  invFun x := ⟨x.n, x.c, representable_fak_iff.mp x.valid⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- … and the identification preserves values. -/
theorem equivHori_val (x : Hori) : (equivHori x).val = x.val :=
  evb_fak (representable_fak_iff.mpr x.valid)

/-- … and horizon sizes: `B_n = (n+1)!`. -/
theorem equivHori_size (x : Hori) : size Basis.fak (equivHori x).n = (x.n + 1).factorial :=
  size_fak x.n

/-- … and fractions (Cantor coordinate, register S28). -/
theorem equivHori_frac (x : Hori) : (equivHori x).frac = x.frac := by
  rw [HB.frac, equivHori_val, equivHori_size, Hori.frac]

/-- … and the one `u`. -/
theorem equivHori_u : equivHori Hori.u = HB.u Basis.fak := rfl

end Horimetrik.Basen
