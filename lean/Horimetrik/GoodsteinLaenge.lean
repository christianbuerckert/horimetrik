/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.GoodsteinF

/-!
# The length of Goodstein sequences in mixed-radix systems

For a monotone base sequence `b`, a Goodstein step in the new horizon `N = n + 1` acts on the
shape explicitly: if `d` is the lowest index with `c_d ≠ 0`, the new shape is

`gPred(N, c) = c - e_d + ∑_{e<d} (b_{N-e} - 1) · e_e`,

i.e. the lowest nonzero digit drops by one and all digits below jump to their maximum
(`goodsteinStep_c`). The reason is the "all nines" identity
`∑_{e<d} (b_{N-e} - 1) · W_N(e) = W_N(d) - 1` (`evb_lowFill`).

From this explicit form we read off the length of every Goodstein sequence, measured by the
horizon in which it reaches the shape `0`:

* `goodsteinLength hb x` is the number of steps until the shape `0`; before that the horizon
  grows by one per step (`goodsteinLength_iterate_n`, `goodsteinLength_spec`,
  `goodsteinLength_ne_zero`);
* for the unit shape of degree `d` in horizon `n` the final horizon is `gF b d n`
  (`goodsteinLength_single`, `goodsteinLength_unit`);
* for an arbitrary element `(n, c)` the final horizon is
  `F_{n-1}^{c_{n-1}} ∘ ⋯ ∘ F_1^{c_1} ∘ F_0^{c_0} (n)`, the digit `0` first
  (`goodsteinLength_eq_iterGF`);
* in the factorial system `F_1(n) = 2n + 2` and `F_2(n) = (n + 2) · 2^{n+1} - 2`
  (`gF_fak_one`, `gF_fak_two`).
-/

namespace Horimetrik.Basen

variable {b : Basis}

/-! ### The explicit predecessor -/

/-- `W_n(d+1) = W_n(d) · b_{n-d}`: the weights split off at the bottom as well. -/
lemma weight_succ_right (n d : ℕ) : weight b n (d + 1) = weight b n d * b (n - d) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [weight_succ, ih, weight_succ, Nat.sub_sub, add_comm 1 d]
    ring

/-- The digits below `d` at their maximum in horizon `N`: `∑_{e<d} (b_{N-e} - 1) · e_e`. -/
noncomputable def lowFill (b : Basis) (N : ℕ) : ℕ → Struk
  | 0 => 0
  | d + 1 => lowFill b N d + Finsupp.single d (b (N - d) - 1)

lemma lowFill_apply (N d i : ℕ) :
    lowFill b N d i = if i < d then b (N - i) - 1 else 0 := by
  induction d with
  | zero => simp [lowFill]
  | succ d ih =>
    simp only [lowFill, Finsupp.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> first | omega | (subst_vars; simp_all)

/-- **All nines:** `∑_{e<d} (b_{N-e} - 1) · W_N(e) = W_N(d) - 1` for `d ≤ N`. -/
lemma evb_lowFill {N d : ℕ} (h : d ≤ N) : evb b N (lowFill b N d) + 1 = weight b N d := by
  induction d with
  | zero => simp [lowFill]
  | succ d ih =>
    obtain ⟨B, hB⟩ : ∃ B, b (N - d) = B + 1 :=
      ⟨b (N - d) - 1, by have := b.two_le (N - d) (by omega); omega⟩
    rw [lowFill, evb_add, evb_single, weight_succ_right, hB, Nat.add_sub_cancel,
      ← ih (by omega)]
    ring

/-- The lowest index of a nonzero shape (`0` for the zero shape). -/
noncomputable def lowIdx (c : Struk) : ℕ :=
  if h : c.support.Nonempty then c.support.min' h else 0

lemma lowIdx_spec {c : Struk} (hc : c ≠ 0) :
    c (lowIdx c) ≠ 0 ∧ ∀ i < lowIdx c, c i = 0 := by
  have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc
  simp only [lowIdx, hne, dite_true]
  refine ⟨Finsupp.mem_support_iff.mp (Finset.min'_mem _ _), fun i hi => ?_⟩
  by_contra h
  exact absurd (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr h)) (by omega)

/-- The explicit Goodstein predecessor in horizon `N`: the lowest nonzero digit drops by one,
the digits below it jump to `b_{N-e} - 1`. -/
noncomputable def gPred (b : Basis) (N : ℕ) (c : Struk) : Struk :=
  lowFill b N (lowIdx c) + (c - Finsupp.single (lowIdx c) 1)

/-- Shapes all of whose indices are at least `d`. -/
def AboveEq (d : ℕ) (c : Struk) : Prop := ∀ i ∈ c.support, d ≤ i

lemma AboveEq.zero (d : ℕ) : AboveEq d 0 := by simp [AboveEq]

lemma AboveEq.add {d : ℕ} {c c' : Struk} (h : AboveEq d c) (h' : AboveEq d c') :
    AboveEq d (c + c') := fun i hi => by
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi | hi
  exacts [h i hi, h' i hi]

lemma AboveEq.single (d a : ℕ) : AboveEq d (Finsupp.single d a) := fun i hi => by
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hi
  split_ifs at hi with h
  · exact h.le
  · exact absurd rfl hi

lemma AboveEq.mono {d d' : ℕ} {c : Struk} (h : AboveEq d c) (hd : d' ≤ d) : AboveEq d' c :=
  fun i hi => hd.trans (h i hi)

lemma lowIdx_single_add {d : ℕ} {hi : Struk} (hhi : AboveEq d hi) :
    lowIdx (Finsupp.single d 1 + hi) = d := by
  have hne : (Finsupp.single d 1 + hi).support.Nonempty :=
    ⟨d, by simp [Finsupp.mem_support_iff]⟩
  simp only [lowIdx, hne, dite_true]
  refine le_antisymm (Finset.min'_le _ _ (by simp [Finsupp.mem_support_iff]))
    (Finset.le_min' _ _ _ fun i hi => ?_)
  exact (AboveEq.single d 1).add hhi i hi

/-- One step on `e_d + hi` with `hi` above `d`: the result is `lowFill + hi`. -/
lemma gPred_single_add (N : ℕ) {d : ℕ} {hi : Struk} (hhi : AboveEq d hi) :
    gPred b N (Finsupp.single d 1 + hi) = lowFill b N d + hi := by
  rw [gPred, lowIdx_single_add hhi, add_tsub_cancel_left]

/-! ### The bridge to `goodsteinStep` -/

/-- **The Goodstein step is the explicit predecessor:** for monotone `b` and a nonzero shape,
`goodsteinStep` raises the horizon by one and replaces the shape by `gPred`. -/
theorem goodsteinStep_c (hb : b.Mono) {x : HB b} (hx : x.c ≠ 0) :
    (goodsteinStep hb x).c = gPred b (x.n + 1) x.c := by
  obtain ⟨hd0, hbelow⟩ := lowIdx_spec hx
  set d := lowIdx x.c with hd
  set hi := x.c - Finsupp.single d 1 with hhi
  have hdn : d < x.n := (x.valid d hd0).1
  have hle : Finsupp.single d 1 ≤ x.c := Finsupp.single_le_iff.mpr (by omega)
  have hsplit : x.c = Finsupp.single d 1 + hi := (add_tsub_cancel_of_le hle).symm
  have hgp : gPred b (x.n + 1) x.c = lowFill b (x.n + 1) d + hi := rfl
  have hxs := x.valid.succ hb
  have hhi_apply : ∀ i, hi i = x.c i - Finsupp.single d 1 i := fun i => by
    rw [hhi, Finsupp.coe_tsub, Pi.sub_apply]
  -- representability of the candidate
  have hrep : Representable b (x.n + 1) (gPred b (x.n + 1) x.c) := by
    intro i hne
    rw [hgp, Finsupp.coe_add, Pi.add_apply, lowFill_apply, hhi_apply] at hne ⊢
    by_cases hid : i < d
    · simp only [hid, ↓reduceIte, hbelow i hid, Nat.zero_sub, add_zero] at hne ⊢
      have := b.two_le (x.n + 1 - i) (by omega)
      exact ⟨by omega, by omega⟩
    · simp only [hid, ↓reduceIte, zero_add] at hne ⊢
      have hc : x.c i ≠ 0 := by omega
      have := hxs i hc
      exact ⟨this.1, by omega⟩
  -- the value
  have hval : evb b (x.n + 1) (gPred b (x.n + 1) x.c) = evb b (x.n + 1) x.c - 1 := by
    have h1 := evb_lowFill (b := b) (N := x.n + 1) (d := d) (by omega)
    conv_rhs => rw [hsplit]
    rw [hgp, evb_add, evb_add, evb_single, one_mul]
    omega
  have hv := goodsteinStep_val hb hx
  have hvalid := (goodsteinStep hb x).valid
  rw [HB.val, goodsteinStep_n hb hx] at hv
  rw [goodsteinStep_n hb hx] at hvalid
  exact eq_of_evb_eq hvalid hrep (by rw [hv, hval])

/-! ### The explicit dynamics on pairs (horizon, shape) -/

/-- The explicit step `(n, c) ↦ (n + 1, gPred(n + 1, c))`. -/
noncomputable def gStep (b : Basis) (s : ℕ × Struk) : ℕ × Struk :=
  (s.1 + 1, gPred b (s.1 + 1) s.2)

lemma gStep_iterate_fst (k : ℕ) (s : ℕ × Struk) : ((gStep b)^[k] s).1 = s.1 + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', gStep, ih, add_assoc]

/-- From `(n, c)`, after `k` explicit steps the shape is `hi`, and every shape before has the
form `lo + hi` with `lo ≠ 0`. -/
def Reach (b : Basis) (n : ℕ) (c : Struk) (k : ℕ) (hi : Struk) : Prop :=
  ((gStep b)^[k] (n, c)).2 = hi ∧
    ∀ j < k, ∃ lo, lo ≠ 0 ∧ ((gStep b)^[j] (n, c)).2 = lo + hi

lemma Reach.refl (n : ℕ) (hi : Struk) : Reach b n hi 0 hi := ⟨rfl, fun _ h => absurd h (by omega)⟩

lemma add_ne_zero_left' {lo r : Struk} (h : lo ≠ 0) : lo + r ≠ 0 := fun h' =>
  h (add_eq_zero.mp h').1

/-- Concatenation of runs. -/
lemma reach_trans' {n k m : ℕ} {c c' hi : Struk} (h1 : ((gStep b)^[k] (n, c)).2 = c')
    (h1' : ∀ j < k, ∃ lo, lo ≠ 0 ∧ ((gStep b)^[j] (n, c)).2 = lo + hi)
    (h2 : Reach b (n + k) c' m hi) : Reach b n c (k + m) hi := by
  have hk : (gStep b)^[k] (n, c) = (n + k, c') := Prod.ext (gStep_iterate_fst k _) h1
  refine ⟨by rw [add_comm, Function.iterate_add_apply, hk]; exact h2.1, fun j hj => ?_⟩
  by_cases hjk : j < k
  · exact h1' j hjk
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + k := ⟨j - k, by omega⟩
    rw [Function.iterate_add_apply, hk]
    exact h2.2 j' (by omega)

lemma Reach.trans {n k m : ℕ} {c c' r hi : Struk} (h1 : Reach b n c k c')
    (h2 : Reach b (n + k) c' m hi) (hr : c' = r + hi) : Reach b n c (k + m) hi :=
  reach_trans' h1.1 (fun j hj => by
    obtain ⟨lo, hlo, h⟩ := h1.2 j hj
    exact ⟨lo + r, add_ne_zero_left' hlo, by rw [h, hr, add_assoc]⟩) h2

/-- The statement (C_d): from `(n, e_d + hi)` one reaches `(gF b d n, hi)`. -/
def CProp (b : Basis) (d : ℕ) : Prop :=
  ∀ n hi, d ≤ n + 1 → AboveEq d hi →
    ∃ k, n + k = gF b d n ∧ Reach b n (Finsupp.single d 1 + hi) k hi

/-- `a` units of digit `j` take `(gF b j)^[a]`. -/
lemma reach_units {j : ℕ} (hC : CProp b j) (a : ℕ) :
    ∀ m hi, j ≤ m + 1 → AboveEq j hi →
      ∃ k, m + k = (gF b j)^[a] m ∧ Reach b m (Finsupp.single j a + hi) k hi := by
  induction a with
  | zero =>
    intro m hi _ _
    exact ⟨0, rfl, by rw [Finsupp.single_zero, zero_add]; exact Reach.refl m hi⟩
  | succ a ih =>
    intro m hi hm hhi
    obtain ⟨k1, hk1, hR1⟩ := hC m (Finsupp.single j a + hi) hm ((AboveEq.single j a).add hhi)
    obtain ⟨k2, hk2, hR2⟩ := ih (m + k1) hi (by omega) hhi
    refine ⟨k1 + k2, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, ← hk1, ← hk2, add_assoc]
    · have : Finsupp.single j (a + 1) + hi = Finsupp.single j 1 + (Finsupp.single j a + hi) := by
        rw [← add_assoc, ← Finsupp.single_add, add_comm 1 a]
      rw [this]
      exact hR1.trans hR2 rfl

/-- `F_{N-1}^{c_{N-1}} ∘ ⋯ ∘ F_1^{c_1} ∘ F_0^{c_0}`, the digit `0` applied first. -/
def iterGF (b : Basis) (c : Struk) : ℕ → ℕ → ℕ
  | 0, m => m
  | N + 1, m => (gF b N)^[c N] (iterGF b c N m)

lemma iterGF_congr {c c' : Struk} {N : ℕ} (h : ∀ j < N, c j = c' j) (m : ℕ) :
    iterGF b c N m = iterGF b c' N m := by
  induction N with
  | zero => rfl
  | succ N ih => rw [iterGF, iterGF, ih (fun j hj => h j (by omega)), h N (by omega)]

/-- Working off the digits `0, 1, …, N-1` in this order. -/
lemma reach_digits (N : ℕ) (hC : ∀ j < N, CProp b j) :
    ∀ c hi m, N ≤ m + 1 → (∀ i ∈ c.support, i < N) → AboveEq N hi →
      ∃ k, m + k = iterGF b c N m ∧ Reach b m (c + hi) k hi := by
  induction N with
  | zero =>
    intro c hi m _ hc _
    have : c = 0 := by
      ext i; by_contra h
      exact absurd (hc i (Finsupp.mem_support_iff.mpr h)) (by omega)
    exact ⟨0, rfl, by rw [this, zero_add]; exact Reach.refl m hi⟩
  | succ N ih =>
    intro c hi m hm hc hhi
    have hc' : ∀ i ∈ (c.erase N).support, i < N := fun i hi' => by
      rw [Finsupp.support_erase, Finset.mem_erase] at hi'
      have := hc i hi'.2
      omega
    obtain ⟨k1, hk1, hR1⟩ := ih (fun j hj => hC j (by omega)) (c.erase N)
      (Finsupp.single N (c N) + hi) m (by omega) hc'
      ((AboveEq.single N (c N)).add (hhi.mono (by omega)))
    obtain ⟨k2, hk2, hR2⟩ :=
      reach_units (hC N (by omega)) (c N) (m + k1) hi (by omega) (hhi.mono (by omega))
    refine ⟨k1 + k2, ?_, ?_⟩
    · rw [iterGF, ← add_assoc, hk2, hk1,
        iterGF_congr (fun j hj => Finsupp.erase_ne (by omega : j ≠ N))]
    · have : c + hi = c.erase N + (Finsupp.single N (c N) + hi) := by
        rw [← add_assoc, Finsupp.erase_add_single]
      rw [this]
      exact hR1.trans hR2 rfl

lemma iterGF_lowFill {n d : ℕ} (hd : d ≤ n + 1) :
    ∀ j ≤ d, iterGF b (lowFill b (n + 1) d) j (n + 1) = gF b j n := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterGF, ih (by omega), lowFill_apply]
    simp only [show j < d by omega, ↓reduceIte]
    rw [gF_succ, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel]
    have := b.two_le (n + 1 - j) (by omega)
    omega

/-- **(C_d):** from `(n, e_d + hi)`, `hi` above `d`, the explicit dynamics reaches
`(gF b d n, hi)`, and the part below `hi` is never zero on the way. -/
theorem cProp (d : ℕ) : CProp b d := by
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
    intro n hi hd hhi
    have hlow : ∀ i ∈ (lowFill b (n + 1) d).support, i < d := fun i hi' => by
      rw [Finsupp.mem_support_iff, lowFill_apply] at hi'
      split_ifs at hi' with h
      · exact h
      · exact absurd rfl hi'
    obtain ⟨k1, hk1, hR1⟩ := reach_digits d ihd (lowFill b (n + 1) d) hi (n + 1) (by omega)
      hlow hhi
    refine ⟨1 + k1, ?_, reach_trans' (k := 1) ?_ ?_ hR1⟩
    · rw [← add_assoc, hk1, iterGF_lowFill hd d le_rfl]
    · change gPred b (n + 1) (Finsupp.single d 1 + hi) = _
      rw [gPred_single_add _ hhi]
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact ⟨Finsupp.single d 1, by simp, rfl⟩

/-! ### The length of Goodstein sequences -/

/-- The number of Goodstein steps until the shape `0`. -/
noncomputable def goodsteinLength (hb : b.Mono) (x : HB b) : ℕ := Nat.find (goodstein hb x)

lemma goodsteinLength_spec (hb : b.Mono) (x : HB b) :
    ((goodsteinStep hb)^[goodsteinLength hb x] x).c = 0 :=
  Nat.find_spec (goodstein hb x)

lemma goodsteinLength_ne_zero (hb : b.Mono) (x : HB b) {k : ℕ} (hk : k < goodsteinLength hb x) :
    ((goodsteinStep hb)^[k] x).c ≠ 0 :=
  Nat.find_min (goodstein hb x) hk

/-- As long as all shapes before are nonzero, the Goodstein sequence follows `gStep`. -/
lemma goodsteinStep_iterate_eq (hb : b.Mono) (x : HB b) {k : ℕ}
    (h : ∀ j < k, ((goodsteinStep hb)^[j] x).c ≠ 0) :
    (((goodsteinStep hb)^[k] x).n, ((goodsteinStep hb)^[k] x).c) = (gStep b)^[k] (x.n, x.c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← ih (fun j hj => h j (by omega))]
    have hne := h k (by omega)
    exact Prod.ext (goodsteinStep_n hb hne) (goodsteinStep_c hb hne)

/-- **Horizon along the sequence:** after `k ≤ L` steps the horizon is `x.n + k`. -/
theorem goodsteinLength_iterate_n (hb : b.Mono) (x : HB b) {k : ℕ}
    (hk : k ≤ goodsteinLength hb x) : ((goodsteinStep hb)^[k] x).n = x.n + k := by
  have := congrArg Prod.fst
    (goodsteinStep_iterate_eq hb x (k := k) (fun j hj => goodsteinLength_ne_zero hb x (by omega)))
  rw [gStep_iterate_fst] at this
  exact this

/-- An explicit run to the shape `0` determines the length. -/
lemma goodsteinLength_eq_of_reach (hb : b.Mono) (x : HB b) {k : ℕ} (h : Reach b x.n x.c k 0) :
    goodsteinLength hb x = k := by
  have hP : ∀ j < k, ((gStep b)^[j] (x.n, x.c)).2 ≠ 0 := fun j hj => by
    obtain ⟨lo, hlo, h'⟩ := h.2 j hj
    rwa [h', add_zero]
  have key : ∀ j ≤ k, ∀ i < j, ((goodsteinStep hb)^[i] x).c ≠ 0 := by
    intro j hj
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih (by omega) i hi
      · have := congrArg Prod.snd (goodsteinStep_iterate_eq hb x (ih (by omega)))
        simp only at this
        rw [this]
        exact hP i (by omega)
  have hk := congrArg Prod.snd (goodsteinStep_iterate_eq hb x (key k le_rfl))
  simp only at hk
  refine (Nat.find_eq_iff _).mpr ⟨by rw [hk]; exact h.1, fun j hj => key k le_rfl j hj⟩

/-- **The length of the unit sequences:** starting from the shape `e_d` in horizon `n`, the
Goodstein sequence reaches the shape `0` in horizon `gF b d n`. -/
theorem goodsteinLength_single (hb : b.Mono) (x : HB b) {d : ℕ}
    (hx : x.c = Finsupp.single d 1) : x.n + goodsteinLength hb x = gF b d x.n := by
  have hd : d < x.n := (x.valid d (by simp [hx])).1
  obtain ⟨k, hk, hR⟩ := cProp d x.n 0 (by omega) (AboveEq.zero d)
  rw [add_zero, ← hx] at hR
  rw [goodsteinLength_eq_of_reach hb x hR, hk]

/-- The unit element `e_d` of horizon `n > d`. -/
noncomputable def HB.unit (b : Basis) {n d : ℕ} (hd : d < n) : HB b :=
  ⟨n, Finsupp.single d 1,
    representable_single hd (by have := b.two_le (n - d) (by omega); omega)⟩

/-- **The length of the unit sequences**, for the element `⟨n, e_d⟩`. -/
theorem goodsteinLength_unit (hb : b.Mono) {n d : ℕ} (hd : d < n) :
    n + goodsteinLength hb (HB.unit b hd) = gF b d n :=
  goodsteinLength_single hb (HB.unit b hd) rfl

/-- **The length of every Goodstein sequence:** the final horizon is
`F_{n-1}^{c_{n-1}} ∘ ⋯ ∘ F_1^{c_1} ∘ F_0^{c_0} (n)` for `x = (n, c)`, the digit `0` first. -/
theorem goodsteinLength_eq_iterGF (hb : b.Mono) (x : HB b) :
    x.n + goodsteinLength hb x = iterGF b x.c x.n x.n := by
  obtain ⟨k, hk, hR⟩ := reach_digits x.n (fun j _ => cProp j) x.c 0 x.n (by omega)
    (fun i hi => (x.valid i (Finsupp.mem_support_iff.mp hi)).1) (AboveEq.zero _)
  rw [add_zero] at hR
  rw [goodsteinLength_eq_of_reach hb x hR, hk]

/-! ### The factorial system -/

lemma gF_zero_iterate (k m : ℕ) : (gF b 0)^[k] m = m + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, gF_zero, add_assoc]

/-- `F_1(n) = n + b_{n+1}`. -/
lemma gF_one (n : ℕ) : gF b 1 n = n + b (n + 1) := by
  rw [gF_succ, gF_zero_iterate, Nat.sub_zero]

/-- `F_1(n) = 2n + 2` in the factorial system. -/
theorem gF_fak_one (n : ℕ) : gF Basis.fak 1 n = 2 * n + 2 := by
  rw [gF_one, Basis.fak_apply]; ring

/-- `F_2(n) = (n + 2) · 2^{n+1} - 2` in the factorial system. -/
theorem gF_fak_two (n : ℕ) : gF Basis.fak 2 n = (n + 2) * 2 ^ (n + 1) - 2 := by
  have key : ∀ k m, (gF Basis.fak 1)^[k] m + 2 = (m + 2) * 2 ^ k := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply, ih, gF_fak_one]; ring
  rw [gF_succ, Basis.fak_apply, show n + 1 - 1 + 1 = n + 1 by omega]
  have := key (n + 1) n
  omega

end Horimetrik.Basen
