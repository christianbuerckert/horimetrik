/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Basic

/-!
# The structure semiring and the two side-pure semirings (register S3, S11, S16)

* `𝒮` is closed under multiplication: the product formula of falling factorials has
  non-negative integer structure constants (register S3).
* Value side (register S11, paper Thm. 3.1): on `{(n, x) | x < (n+1)!}` the operations
  `(n,x) ⊕ (m,y) = (max(n, m, μ(x+y)), x+y)`, `(n,x) ⊗ (m,y) = (μ(xy), xy)` form a
  commutative semiring without one, and `h ⊗ (1,1) = K_V(h)`.
* Structure side (register S16, paper Thm. 3.3): on `ℋ` the operations
  `(n,P) ⊞ (m,Q) = (max(n, m, σ(P+Q)), P+Q)`, `(n,P) ⊠ (m,Q) = (σ(PQ), PQ)` form a
  commutative semiring without one, `K_S` is a homomorphism, and `h ⊠ (1,1) = K_S(h)`.

Together with `Horimetrik.Seitentreue` this is the classification: both side-pure
arithmetics are law-abiding, no side-mixed one is.
-/

namespace Horimetrik

/-! ### Register S3: the product formula -/

/-- Evaluation as an additive monoid homomorphism. -/
def evHom (x : ℕ) : Struk →+ ℕ where
  toFun c := ev c x
  map_zero' := ev_zero x
  map_add' c c' := ev_add c c' x

lemma ev_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Struk) (x : ℕ) :
    ev (∑ i ∈ s, f i) x = ∑ i ∈ s, ev (f i) x :=
  map_sum (evHom x) f s

/-- Chu–Vandermonde for falling factorials on `ℕ`:
`(a+b)^{\underline n} = ∑_{i+j=n} C(n,i) a^{\underline i} b^{\underline j}`. -/
lemma descFactorial_add_eq_sum (a b n : ℕ) :
    (a + b).descFactorial n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      n.choose ij.1 * (a.descFactorial ij.1 * b.descFactorial ij.2) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_choose_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.choose_mul_factorial_mul_factorial (show ij.1 ≤ n by omega),
    show n - ij.1 = ij.2 by omega]
  ring

/-- Product formula of falling factorials:
`x^{\underline p} · x^{\underline q} = ∑_j C(p,j) C(q,j) j! · x^{\underline{p+q-j}}`. -/
theorem descFactorial_mul (x p q : ℕ) :
    x.descFactorial p * x.descFactorial q =
      ∑ j ∈ Finset.range (min p q + 1),
        p.choose j * q.choose j * j.factorial * x.descFactorial (p + q - j) := by
  rcases lt_or_ge x p with hxp | hpx
  · rw [Nat.descFactorial_of_lt hxp, zero_mul]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Nat.descFactorial_of_lt (by omega : x < p + q - j), mul_zero]
  · obtain ⟨y, rfl⟩ : ∃ y, x = p + y := ⟨x - p, by omega⟩
    rw [descFactorial_add_eq_sum p y q, Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsub : Finset.range (min p q + 1) ⊆ Finset.range (q + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have h1 : (p + y).descFactorial p * y.descFactorial (q - k) =
          (p + y).descFactorial (p + q - k) := by
        have := Nat.descFactorial_mul_descFactorial (n := p + y) (k := p) (m := p + q - k)
          (by omega)
        rw [show p + y - p = y by omega, show p + q - k - p = q - k by omega] at this
        rw [← this, mul_comm]
      rw [Nat.descFactorial_eq_factorial_mul_choose p k, ← h1]
      ring
    · intro k hk hk'
      rw [Finset.mem_range] at hk hk'
      rw [Nat.descFactorial_of_lt (by omega : p < k)]
      ring

/-- The explicit product formula evaluates to the product of the values. -/
lemma ev_mul_formula (c c' : Struk) (x : ℕ) :
    ev (∑ d ∈ c.support, ∑ e ∈ c'.support, ∑ j ∈ Finset.range (min d e + 1),
      Finsupp.single (d + e - j) (c d * c' e * (d.choose j * e.choose j * j.factorial))) x =
      ev c x * ev c' x := by
  rw [ev_finset_sum]
  simp_rw [ev_finset_sum, ev_single]
  rw [show ev c x = ∑ d ∈ c.support, c d * x.descFactorial d from rfl,
    show ev c' x = ∑ e ∈ c'.support, c' e * x.descFactorial e from rfl, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  rw [show c d * x.descFactorial d * (c' e * x.descFactorial e) =
      c d * c' e * (x.descFactorial d * x.descFactorial e) by ring,
    descFactorial_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Register S3:** the product of two structure polynomials is again a structure
polynomial (with coefficients in `ℕ`). -/
theorem exists_ev_mul (c c' : Struk) : ∃ c'' : Struk, ∀ x, ev c'' x = ev c x * ev c' x :=
  ⟨_, ev_mul_formula c c'⟩

/-- The product in `𝒮` (unique by `ev_injective`). -/
noncomputable def Struk.mul (c c' : Struk) : Struk := Classical.choose (exists_ev_mul c c')

theorem ev_mul (c c' : Struk) (x : ℕ) : ev (Struk.mul c c') x = ev c x * ev c' x :=
  Classical.choose_spec (exists_ev_mul c c') x

/-! ### Algebra of `Struk.mul` (via `ev_injective`) -/

theorem Struk.mul_comm (c c' : Struk) : Struk.mul c c' = Struk.mul c' c :=
  ev_injective fun x => by rw [ev_mul, ev_mul, Nat.mul_comm]

theorem Struk.mul_assoc (c c' c'' : Struk) :
    Struk.mul (Struk.mul c c') c'' = Struk.mul c (Struk.mul c' c'') :=
  ev_injective fun x => by rw [ev_mul, ev_mul, ev_mul, ev_mul, Nat.mul_assoc]

theorem Struk.mul_add (c c' c'' : Struk) :
    Struk.mul c (c' + c'') = Struk.mul c c' + Struk.mul c c'' :=
  ev_injective fun x => by rw [ev_mul, ev_add, ev_add, ev_mul, ev_mul, Nat.mul_add]

theorem Struk.zero_mul (c : Struk) : Struk.mul 0 c = 0 :=
  ev_injective fun x => by rw [ev_mul, ev_zero, Nat.zero_mul]

theorem Struk.mul_zero (c : Struk) : Struk.mul c 0 = 0 := by
  rw [Struk.mul_comm, Struk.zero_mul]

theorem Struk.mul_one (c : Struk) : Struk.mul c (Finsupp.single 0 1) = c :=
  ev_injective fun x => by rw [ev_mul, ev_single]; simp

/-- The product in `𝒮` is given by the product formula (no choice involved). -/
theorem Struk.mul_eq (c c' : Struk) :
    Struk.mul c c' = ∑ d ∈ c.support, ∑ e ∈ c'.support, ∑ j ∈ Finset.range (min d e + 1),
      Finsupp.single (d + e - j) (c d * c' e * (d.choose j * e.choose j * j.factorial)) :=
  ev_injective fun x => by rw [ev_mul, ev_mul_formula]

/-! ### Value side (register S11) -/

lemma exists_lt_factorial (x : ℕ) : ∃ n, x < (n + 1).factorial :=
  ⟨x, Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.self_le_factorial _)⟩

/-- The minimal horizon `μ(x) = min {n | x < (n+1)!}` (register D6). -/
def mu (x : ℕ) : ℕ := Nat.find (exists_lt_factorial x)

lemma lt_factorial_mu (x : ℕ) : x < (mu x + 1).factorial := Nat.find_spec (exists_lt_factorial x)

lemma lt_factorial_of_mu_le {x n : ℕ} (h : mu x ≤ n) : x < (n + 1).factorial :=
  Nat.lt_of_lt_of_le (lt_factorial_mu x) (Nat.factorial_le (by omega))

lemma mu_le_iff {x n : ℕ} : mu x ≤ n ↔ x < (n + 1).factorial :=
  ⟨lt_factorial_of_mu_le, fun h => Nat.find_min' (exists_lt_factorial x) h⟩

/-- `μ` is monotone. -/
lemma mu_mono {x y : ℕ} (h : x ≤ y) : mu x ≤ mu y :=
  mu_le_iff.mpr (Nat.lt_of_le_of_lt h (lt_factorial_mu y))

@[simp] lemma mu_zero : mu 0 = 0 :=
  Nat.le_zero.mp (mu_le_iff.mpr (by decide))

@[simp] lemma mu_one : mu 1 = 1 := by
  have h1 : mu 1 ≤ 1 := mu_le_iff.mpr (by decide)
  have h2 : ¬ mu 1 ≤ 0 := fun h => absurd (mu_le_iff.mp h) (by decide)
  omega

/-- Hori numbers in value coordinates `(n, x)` with `0 ≤ x < (n+1)!`. -/
@[ext] structure HoriV where
  n : ℕ
  x : ℕ
  valid : x < (n + 1).factorial

/-- `(n,x) ⊕ (m,y) = (max(n, m, μ(x+y)), x+y)`. -/
def HoriV.add (a b : HoriV) : HoriV :=
  ⟨max (max a.n b.n) (mu (a.x + b.x)), a.x + b.x, lt_factorial_of_mu_le (le_max_right _ _)⟩

/-- `(n,x) ⊗ (m,y) = (μ(xy), xy)`. -/
def HoriV.mul (a b : HoriV) : HoriV := ⟨mu (a.x * b.x), a.x * b.x, lt_factorial_mu _⟩

/-- `(0, 0)`. -/
def HoriV.zero : HoriV := ⟨0, 0, by decide⟩

/-- `(1, 1)`, the one in its smallest home. -/
def HoriV.one : HoriV := ⟨1, 1, by decide⟩

/-- The value compactification `K_V(n, x) = (μ(x), x)` (register D6). -/
def HoriV.KV (a : HoriV) : HoriV := ⟨mu a.x, a.x, lt_factorial_mu _⟩

theorem HoriV.add_comm (a b : HoriV) : a.add b = b.add a := by
  refine HoriV.ext ?_ (Nat.add_comm _ _)
  simp only [HoriV.add]
  rw [Nat.add_comm a.x b.x, max_comm a.n b.n]

theorem HoriV.add_assoc (a b c : HoriV) : (a.add b).add c = a.add (b.add c) := by
  refine HoriV.ext ?_ (Nat.add_assoc _ _ _)
  simp only [HoriV.add]
  have h1 := mu_mono (show a.x + b.x ≤ a.x + b.x + c.x by omega)
  have h2 := mu_mono (show b.x + c.x ≤ a.x + b.x + c.x by omega)
  rw [← Nat.add_assoc]
  omega

theorem HoriV.mul_comm (a b : HoriV) : a.mul b = b.mul a := by
  simp only [HoriV.mul, Nat.mul_comm a.x b.x]

theorem HoriV.mul_assoc (a b c : HoriV) : (a.mul b).mul c = a.mul (b.mul c) := by
  simp only [HoriV.mul, Nat.mul_assoc]

theorem HoriV.left_distrib (a b c : HoriV) : a.mul (b.add c) = (a.mul b).add (a.mul c) := by
  refine HoriV.ext ?_ (Nat.mul_add _ _ _)
  simp only [HoriV.mul, HoriV.add]
  have h1 := mu_mono (show a.x * b.x ≤ a.x * b.x + a.x * c.x by omega)
  have h2 := mu_mono (show a.x * c.x ≤ a.x * b.x + a.x * c.x by omega)
  rw [Nat.mul_add]
  omega

theorem HoriV.zero_add (a : HoriV) : HoriV.zero.add a = a := by
  refine HoriV.ext ?_ (Nat.zero_add _)
  simp only [HoriV.add, HoriV.zero, Nat.zero_add]
  have := mu_le_iff.mpr a.valid
  omega

theorem HoriV.zero_mul (a : HoriV) : HoriV.zero.mul a = HoriV.zero := by
  simp only [HoriV.mul, HoriV.zero, Nat.zero_mul, mu_zero]

/-- There is no multiplicative one (it fails at `(1, 0)`). -/
theorem HoriV.no_one : ¬ ∃ e : HoriV, ∀ a, e.mul a = a := by
  rintro ⟨e, he⟩
  have h := congrArg HoriV.n (he ⟨1, 0, by decide⟩)
  simp [HoriV.mul, mu_zero] at h

/-- **Register S11:** `h ⊗ (1,1) = K_V(h)`. -/
theorem HoriV.mul_one_eq_KV (a : HoriV) : a.mul HoriV.one = a.KV := by
  simp only [HoriV.mul, HoriV.one, HoriV.KV, Nat.mul_one]

/-- The `K_V`-fixed points `(μ(x), x)` form a copy of `(ℕ, +, ·)` with one `(1,1)`. -/
theorem HoriV.KV_add_KV (a b : HoriV) : a.KV.add b.KV = (a.add b).KV := by
  refine HoriV.ext ?_ rfl
  simp only [HoriV.add, HoriV.KV]
  have h1 := mu_mono (show a.x ≤ a.x + b.x by omega)
  have h2 := mu_mono (show b.x ≤ a.x + b.x by omega)
  omega

theorem HoriV.KV_mul_KV (a b : HoriV) : a.KV.mul b.KV = a.mul b := rfl

theorem HoriV.one_isKV : HoriV.one.KV = HoriV.one := by
  simp only [HoriV.one, HoriV.KV, mu_one]

theorem HoriV.right_distrib (a b c : HoriV) : (a.add b).mul c = (a.mul c).add (b.mul c) := by
  rw [HoriV.mul_comm (a.add b) c, HoriV.left_distrib, HoriV.mul_comm c a, HoriV.mul_comm c b]
theorem HoriV.mul_zero (a : HoriV) : a.mul HoriV.zero = HoriV.zero := by
  rw [HoriV.mul_comm, HoriV.zero_mul]

/-- The `K_V`-fixed point `(μ(x), x)` of a natural number. -/
def HoriV.fixV (x : ℕ) : HoriV := ⟨mu x, x, lt_factorial_mu x⟩

/-- **Register S11:** the `K_V`-fixed points are exactly the image of `fixV`, and `fixV` is an
isomorphism of `(ℕ, +, ·, 1)` onto them. -/
theorem HoriV.range_fixV : Set.range HoriV.fixV = {a | a.KV = a} := by
  ext a
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ rfl, fun h => ⟨a.x, h⟩⟩
theorem HoriV.fixV_injective : Function.Injective HoriV.fixV := fun _ _ h => congrArg HoriV.x h
theorem HoriV.fixV_add (x y : ℕ) : HoriV.fixV (x + y) = (HoriV.fixV x).add (HoriV.fixV y) := by
  refine HoriV.ext ?_ rfl
  simp only [HoriV.fixV, HoriV.add]
  have h1 := mu_mono (show x ≤ x + y by omega)
  have h2 := mu_mono (show y ≤ x + y by omega)
  omega
theorem HoriV.fixV_mul (x y : ℕ) : HoriV.fixV (x * y) = (HoriV.fixV x).mul (HoriV.fixV y) :=
  rfl
theorem HoriV.fixV_one : HoriV.fixV 1 = HoriV.one := HoriV.ext mu_one rfl

/-! ### Structure side (register S16) -/

/-- `(n,P) ⊞ (m,Q) = (max(n, m, σ(P+Q)), P+Q)`. -/
noncomputable def Hori.boxplus (a b : Hori) : Hori :=
  ⟨max (max a.n b.n) (sigma (a.c + b.c)), a.c + b.c, le_max_right _ _⟩

/-- `(n,P) ⊠ (m,Q) = (σ(PQ), PQ)`. -/
noncomputable def Hori.boxtimes (a b : Hori) : Hori :=
  ⟨sigma (Struk.mul a.c b.c), Struk.mul a.c b.c, le_rfl⟩

/-- `(0, 0)`. -/
def Hori.zero : Hori := ⟨0, 0, by simp⟩

/-- `(1, 1)`: horizon 1, structure polynomial `1`. -/
noncomputable def Hori.one : Hori := ⟨1, Finsupp.single 0 1, by simp [sigma_single]⟩

/-- The structure compactification `K_S(n, P) = (σ(P), P)` (register D6). -/
def Hori.KS (a : Hori) : Hori := ⟨sigma a.c, a.c, le_rfl⟩

theorem Hori.boxplus_comm (a b : Hori) : a.boxplus b = b.boxplus a := by
  refine Hori.ext ?_ (add_comm _ _)
  simp only [Hori.boxplus]
  rw [add_comm a.c b.c, max_comm a.n b.n]

theorem Hori.boxplus_assoc (a b c : Hori) :
    (a.boxplus b).boxplus c = a.boxplus (b.boxplus c) := by
  refine Hori.ext ?_ (add_assoc _ _ _)
  simp only [Hori.boxplus]
  have h1 := sigma_le_sigma_add_left (a.c + b.c) c.c
  have h2 := sigma_le_sigma_add_right a.c (b.c + c.c)
  rw [← add_assoc] at h2 ⊢
  omega

theorem Hori.boxtimes_comm (a b : Hori) : a.boxtimes b = b.boxtimes a := by
  simp only [Hori.boxtimes, Struk.mul_comm a.c b.c]

theorem Hori.boxtimes_assoc (a b c : Hori) :
    (a.boxtimes b).boxtimes c = a.boxtimes (b.boxtimes c) := by
  simp only [Hori.boxtimes, Struk.mul_assoc]

theorem Hori.left_distrib (a b c : Hori) :
    a.boxtimes (b.boxplus c) = (a.boxtimes b).boxplus (a.boxtimes c) := by
  refine Hori.ext ?_ (Struk.mul_add _ _ _)
  simp only [Hori.boxtimes, Hori.boxplus]
  have h1 := sigma_le_sigma_add_left (Struk.mul a.c b.c) (Struk.mul a.c c.c)
  have h2 := sigma_le_sigma_add_right (Struk.mul a.c b.c) (Struk.mul a.c c.c)
  rw [Struk.mul_add]
  omega

theorem Hori.zero_boxplus (a : Hori) : Hori.zero.boxplus a = a := by
  refine Hori.ext ?_ (zero_add _)
  simp only [Hori.boxplus, Hori.zero, zero_add]
  have := a.valid
  omega

theorem Hori.zero_boxtimes (a : Hori) : Hori.zero.boxtimes a = Hori.zero := by
  simp only [Hori.boxtimes, Hori.zero, Struk.zero_mul, sigma_zero]

/-- There is no multiplicative one. -/
theorem Hori.no_one : ¬ ∃ e : Hori, ∀ a, e.boxtimes a = a := by
  rintro ⟨e, he⟩
  have h := congrArg Hori.n (he ⟨1, 0, by simp⟩)
  simp [Hori.boxtimes, Struk.mul_zero] at h

/-- **Register S16 (duality):** `h ⊠ (1,1) = K_S(h)` — the same element `(1,1)` that carries
`K_V` on the value side. -/
theorem Hori.boxtimes_one_eq_KS (a : Hori) : a.boxtimes Hori.one = a.KS := by
  simp only [Hori.boxtimes, Hori.one, Hori.KS, Struk.mul_one]

/-- `K_S` is a homomorphism for both operations. -/
theorem Hori.KS_boxplus (a b : Hori) : (a.boxplus b).KS = a.KS.boxplus b.KS := by
  refine Hori.ext ?_ rfl
  simp only [Hori.boxplus, Hori.KS]
  have h1 := sigma_le_sigma_add_left a.c b.c
  have h2 := sigma_le_sigma_add_right a.c b.c
  omega

theorem Hori.KS_boxtimes (a b : Hori) : (a.boxtimes b).KS = a.KS.boxtimes b.KS := rfl

/-- The `K_S`-fixed point `(σ(P), P)` of a structure polynomial. -/
def Hori.fixS (c : Struk) : Hori := ⟨sigma c, c, le_rfl⟩

/-- The `K_S`-fixed points form a copy of `𝒮`. -/
theorem Hori.fixS_boxplus (c c' : Struk) :
    (Hori.fixS c).boxplus (Hori.fixS c') = Hori.fixS (c + c') := by
  refine Hori.ext ?_ rfl
  simp only [Hori.boxplus, Hori.fixS]
  have h1 := sigma_le_sigma_add_left c c'
  have h2 := sigma_le_sigma_add_right c c'
  omega

theorem Hori.fixS_boxtimes (c c' : Struk) :
    (Hori.fixS c).boxtimes (Hori.fixS c') = Hori.fixS (Struk.mul c c') := rfl

theorem Hori.right_distrib (a b c : Hori) :
    (a.boxplus b).boxtimes c = (a.boxtimes c).boxplus (b.boxtimes c) := by
  rw [Hori.boxtimes_comm (a.boxplus b) c, Hori.left_distrib, Hori.boxtimes_comm c a,
    Hori.boxtimes_comm c b]
theorem Hori.boxtimes_zero (a : Hori) : a.boxtimes Hori.zero = Hori.zero := by
  rw [Hori.boxtimes_comm, Hori.zero_boxtimes]
theorem Hori.one_eq_u : Hori.one = Hori.u := rfl

/-- **Register S16:** the `K_S`-fixed points are exactly the image of `fixS`, and `fixS` is an
isomorphism of `(𝒮, +, ·, 1)` onto them. -/
theorem Hori.range_fixS : Set.range Hori.fixS = {a | a.KS = a} := by
  ext a
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨c, hc⟩ => hc ▸ rfl, fun h => ⟨a.c, h⟩⟩
theorem Hori.fixS_injective : Function.Injective Hori.fixS := fun _ _ h => congrArg Hori.c h
theorem Hori.fixS_one : Hori.fixS (Finsupp.single 0 1) = Hori.one :=
  Hori.ext (sigma_single one_ne_zero) rfl

end Horimetrik
