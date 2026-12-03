/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Ordnung

/-!
# The hereditary norm below `ε₀`

The norm `σ` of shapes below `ω^ω` (`Horimetrik.sigma`) extends hereditarily to Mathlib's
ordinal notations below `ε₀` (`ONote`, `NONote`):
`σ(0) = 0`, `σ(ω^{α₁} c₁ + ⋯ + ω^{αₖ} cₖ) = max_i (σ(αᵢ) + cᵢ)`.

Results:
* the norm `hsigma` on `ONote` and `nsigma` on normal forms;
* a normal form is determined by its coefficients (`eq_of_coeff`);
* **the balls `B_k = {o < ε₀ : σ(o) ≤ k}` are finite** (`ball_finite`): the exponents of an
  element of `B_{k+1}` lie in `B_k` and its coefficients are `≤ k + 1`;
* **their sizes** (`ncard_ball_succ`): `|B_{k+1}| = ∏_{e ∈ B_k} (k + 2 - σ(e))`, an element of
  `B_{k+1}` being exactly a choice of a coefficient `c_e ≤ k + 1 - σ(e)` for every `e ∈ B_k`;
  explicitly `B_1 = {0, 1}`, `B_2 = {0, 1, 2, ω, ω + 1, ω + 2}` and
  `|B_0| = 1`, `|B_1| = 2`, `|B_2| = 6`, `|B_3| = 192`;
* the predecessor `pred k o` of `o ≠ 0` in `B_k` (`pred_lt`, `pred_mem_ball`, `le_pred`);
* **the hereditary Goodstein theorem** (`goodstein`): the step `(k, o) ↦ (k + 1, pred (k + 1) o)`
  reaches `o = 0` after finitely many steps;
* compatibility with shapes: the embedding `ofShape : Struk → NONote` denotes `toOrd c`
  (`repr_ofShape`), keeps the norm (`nsigma_ofShape`) and the shape order
  (`ofShape_lt_ofShape_iff`).
-/

namespace Horimetrik.Erblich

open ONote Ordinal

/-- The hereditary norm on ordinal notations:
`σ(0) = 0`, `σ(ω^e · n + a) = max (σ(e) + n) (σ(a))`. -/
def hsigma : ONote → ℕ
  | .zero => 0
  | .oadd e n a => max (hsigma e + n) (hsigma a)

@[simp] lemma hsigma_zero : hsigma 0 = 0 := rfl

@[simp] lemma hsigma_oadd (e : ONote) (n : ℕ+) (a : ONote) :
    hsigma (.oadd e n a) = max (hsigma e + n) (hsigma a) := rfl

/-- The coefficient of `ω^x` in a notation (first occurrence). -/
def coeff : ONote → ONote → ℕ
  | .zero, _ => 0
  | .oadd e n a, x => if x = e then n else coeff a x

@[simp] lemma coeff_zero (x : ONote) : coeff 0 x = 0 := rfl

lemma coeff_oadd (e : ONote) (n : ℕ+) (a x : ONote) :
    coeff (.oadd e n a) x = if x = e then (n : ℕ) else coeff a x := rfl

lemma lt_of_coeff_ne_zero {a : ONote} {b : Ordinal} (h : NFBelow a b) {x : ONote}
    (hx : coeff a x ≠ 0) : ONote.repr x < b := by
  induction h with
  | zero => simp at hx
  | oadd' _ _ h₃ _ ih₂ =>
    rw [coeff_oadd] at hx
    split_ifs at hx with hxe
    · subst hxe; exact h₃
    · exact (ih₂ hx).trans h₃

lemma coeff_bound {o : ONote} (h : NF o) {x : ONote} (hx : coeff o x ≠ 0) :
    NF x ∧ hsigma x + coeff o x ≤ hsigma o := by
  induction o with
  | zero => simp at hx
  | oadd e n a _ iha =>
    rw [coeff_oadd] at hx ⊢
    split_ifs at hx ⊢ with hxe
    · subst hxe; exact ⟨h.fst, by simp⟩
    · obtain ⟨h1, h2⟩ := iha h.snd hx
      exact ⟨h1, h2.trans (by simp)⟩

/-- A normal form is determined by its coefficients. -/
theorem eq_of_coeff {o₁ o₂ : ONote} (h₁ : NF o₁) (h₂ : NF o₂)
    (h : ∀ x, coeff o₁ x = coeff o₂ x) : o₁ = o₂ := by
  induction o₁ generalizing o₂ with
  | zero =>
    cases o₂ with
    | zero => rfl
    | oadd e n a =>
      have := h e; simp [coeff_oadd] at this; exact absurd this.symm n.ne_zero
  | oadd e₁ n₁ a₁ _ iha =>
    cases o₂ with
    | zero => have := h e₁; simp [coeff_oadd] at this
    | oadd e₂ n₂ a₂ =>
      have he : e₁ = e₂ := by
        have := h₁.fst; have := h₂.fst
        rw [← repr_inj]
        rcases lt_trichotomy (ONote.repr e₁) (ONote.repr e₂) with hl | heq | hl
        · exfalso
          have hne : e₂ ≠ e₁ := fun h => (ne_of_lt hl) (by rw [h])
          have hx := h e₂
          rw [coeff_oadd, coeff_oadd, ite_eq_left rfl, ite_eq_right hne] at hx
          exact (lt_of_coeff_ne_zero h₁.snd' (by rw [hx]; exact n₂.ne_zero)).not_ge hl.le
        · exact heq
        · exfalso
          have hne : e₁ ≠ e₂ := fun h => (ne_of_lt hl) (by rw [h])
          have hx := h e₁
          rw [coeff_oadd, coeff_oadd, ite_eq_left rfl, ite_eq_right hne] at hx
          exact (lt_of_coeff_ne_zero h₂.snd' (by rw [← hx]; exact n₁.ne_zero)).not_ge hl.le
      subst he
      have hn : n₁ = n₂ := by
        have := h e₁
        rw [coeff_oadd, coeff_oadd, ite_eq_left rfl, ite_eq_left rfl] at this
        exact PNat.coe_inj.mp this
      subst hn
      rw [iha h₁.snd h₂.snd fun x => ?_]
      by_cases hx : x = e₁
      · subst hx
        have z : ∀ {a : ONote}, NFBelow a (ONote.repr x) → coeff a x = 0 := fun ha => by
          by_contra hne; exact (lt_of_coeff_ne_zero ha hne).false
        rw [z h₁.snd', z h₂.snd']
      · have := h x
        rwa [coeff_oadd, coeff_oadd, ite_eq_right hx, ite_eq_right hx] at this

/-! ### The norm on normal forms and the finite balls -/

/-- The hereditary norm on normal forms. -/
def nsigma (o : NONote) : ℕ := hsigma o.1

/-- The ball `B_k = {o < ε₀ : σ(o) ≤ k}`. -/
def ball (k : ℕ) : Set NONote := {o | nsigma o ≤ k}

lemma mem_ball {k : ℕ} {o : NONote} : o ∈ ball k ↔ nsigma o ≤ k := Iff.rfl

lemma eq_zero_of_hsigma_eq_zero {o : ONote} (h : hsigma o = 0) : o = 0 := by
  cases o with
  | zero => rfl
  | oadd e n a => simp at h

lemma ball_zero : ball 0 = {0} := by
  ext o
  simp only [mem_ball, nonpos_iff_eq_zero, Set.mem_singleton_iff]
  refine ⟨fun h => Subtype.ext (eq_zero_of_hsigma_eq_zero h), fun h => ?_⟩
  subst h; rfl

/-- The exponents of an element of `B_{k+1}` lie in `B_k`, its coefficients are `≤ k+1`;
a normal form is determined by its coefficients, so `B_{k+1}` injects into the finite set of
functions `B_k → {0, …, k+1}`. -/
theorem ball_succ_finite {k : ℕ} (hk : (ball k).Finite) : (ball (k + 1)).Finite := by
  set T : Set ONote := Subtype.val '' ball k
  have : Finite T := (hk.image _).to_subtype
  let f : NONote → (T → ℕ) := fun o x => coeff o.1 x
  -- a coefficient outside `T` vanishes on `B_{k+1}`
  have hout : ∀ o ∈ ball (k + 1), ∀ x, coeff o.1 x ≠ 0 → x ∈ T ∧ coeff o.1 x ≤ k + 1 := by
    intro o ho x hx
    obtain ⟨hnf, hle⟩ := coeff_bound o.2 hx
    refine ⟨⟨⟨x, hnf⟩, ?_, rfl⟩, ?_⟩
    · show hsigma x ≤ k
      have := mem_ball.mp ho; unfold nsigma at this; omega
    · have := mem_ball.mp ho; unfold nsigma at this; omega
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Iic (k + 1)) fun _ => Set.finite_Iic _).subset ?_
    rintro _ ⟨o, ho, rfl⟩ x -
    by_cases hx : coeff o.1 x = 0
    · simp [f, hx]
    · exact (hout o ho x hx).2
  · intro o₁ h₁ o₂ h₂ he
    refine Subtype.ext (eq_of_coeff o₁.2 o₂.2 fun x => ?_)
    by_cases hx : x ∈ T
    · exact congrFun he ⟨x, hx⟩
    · have z : ∀ o ∈ ball (k + 1), coeff o.1 x = 0 := fun o ho => by
        by_contra hne; exact hx (hout o ho x hne).1
      rw [z _ h₁, z _ h₂]

/-- **The balls are finite:** for every `k`, `{o < ε₀ : σ(o) ≤ k}` is finite. -/
theorem ball_finite (k : ℕ) : (ball k).Finite := by
  induction k with
  | zero => rw [ball_zero]; exact Set.finite_singleton _
  | succ k ih => exact ball_succ_finite ih

lemma zero_mem_ball (k : ℕ) : (0 : NONote) ∈ ball k := Nat.zero_le _

lemma zero_le' (o : NONote) : 0 ≤ o := show ONote.repr 0 ≤ ONote.repr o.1 by simp

lemma zero_lt_of_ne {o : NONote} (h : o ≠ 0) : 0 < o := lt_of_le_of_ne (zero_le' o) (Ne.symm h)

/-! ### The predecessor in a ball -/

lemma below_finite (k : ℕ) (o : NONote) : (Set.Iio o ∩ ball k).Finite :=
  (ball_finite k).inter_of_right _

/-- The predecessor of `o ≠ 0` in the ball `B_k`: the largest `p < o` with `σ(p) ≤ k`
(and `0` for `o = 0`). -/
noncomputable def pred (k : ℕ) (o : NONote) : NONote :=
  if h : o = 0 then 0 else
    (below_finite k o).toFinset.max'
      ⟨0, (below_finite k o).mem_toFinset.mpr ⟨zero_lt_of_ne h, zero_mem_ball k⟩⟩

lemma pred_spec {k : ℕ} {o : NONote} (h : o ≠ 0) : pred k o ∈ Set.Iio o ∩ ball k := by
  rw [pred, dite_eq_right h, ← (below_finite k o).mem_toFinset]
  exact Finset.max'_mem _ _

lemma pred_lt {k : ℕ} {o : NONote} (h : o ≠ 0) : pred k o < o := (pred_spec h).1

lemma pred_mem_ball (k : ℕ) (o : NONote) : pred k o ∈ ball k := by
  by_cases h : o = 0
  · rw [pred, dite_eq_left h]; exact zero_mem_ball k
  · exact (pred_spec h).2

lemma le_pred {k : ℕ} {o p : NONote} (hp : p < o) (hk : p ∈ ball k) : p ≤ pred k o := by
  have h : o ≠ 0 := by rintro rfl; exact not_lt_of_ge (zero_le' p) hp
  rw [pred, dite_eq_right h]
  exact Finset.le_max' _ _ ((below_finite k o).mem_toFinset.mpr ⟨hp, hk⟩)

/-! ### The hereditary Goodstein step -/

/-- The hereditary Goodstein step on pairs `(k, o)`: raise the ball to `k + 1` and go to the
predecessor of `o` there; at `o = 0` the pair stays. -/
noncomputable def step (x : ℕ × NONote) : ℕ × NONote :=
  if x.2 = 0 then x else (x.1 + 1, pred (x.1 + 1) x.2)

lemma step_lt {x : ℕ × NONote} (h : x.2 ≠ 0) : (step x).2 < x.2 := by
  rw [step, ite_eq_right h]; exact pred_lt h

/-- The step stays inside the balls: if `o ∈ B_k`, then the next notation lies in `B_{k+1}`. -/
lemma step_mem_ball {x : ℕ × NONote} (h : x.2 ∈ ball x.1) : (step x).2 ∈ ball (step x).1 := by
  unfold step; split_ifs
  · exact h
  · exact pred_mem_ball _ _

/-- **Hereditary Goodstein theorem:** every sequence of steps reaches `o = 0`. -/
theorem goodstein (x : ℕ × NONote) : ∃ m, (step^[m] x).2 = 0 := by
  obtain ⟨k, o⟩ := x
  induction o using WellFoundedLT.induction generalizing k with
  | _ o ih =>
    by_cases h : o = 0
    · exact ⟨0, h⟩
    · obtain ⟨m, hm⟩ := ih _ (step_lt (x := (k, o)) h) (step (k, o)).1
      exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

/-! ### Compatibility with shapes below `ω^ω` -/

@[simp] lemma hsigma_ofNat (d : ℕ) : hsigma (ONote.ofNat d) = d := by
  cases d <;> simp

/-- The norm of a monomial `ω^d · c` is `d + c`. -/
lemma hsigma_monomial (d : ℕ) (c : ℕ+) : hsigma (.oadd (ONote.ofNat d) c 0) = d + c := by
  simp

/-- `ω^{N-1} c_{N-1} + ⋯ + ω c_1 + c_0` as a notation (zero coefficients skipped). -/
def shapeAux : ℕ → Struk → ONote
  | 0, _ => 0
  | N + 1, c => if c N = 0 then shapeAux N c else .oadd (ONote.ofNat N) (c N).toPNat' (shapeAux N c)

lemma shapeAux_nfBelow (N : ℕ) (c : Struk) : NFBelow (shapeAux N c) (N : Ordinal) := by
  induction N with
  | zero => exact NFBelow.zero
  | succ N ih =>
    rw [shapeAux]
    split_ifs
    · exact ih.mono (by exact_mod_cast N.le_succ)
    · exact NFBelow.oadd (nf_ofNat N) (by rwa [repr_ofNat])
        (by rw [repr_ofNat]; exact_mod_cast N.lt_succ_self)

lemma repr_shapeAux (N : ℕ) (c : Struk) : ONote.repr (shapeAux N c) = Basen.ordAux N c := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [shapeAux, Basen.ordAux_succ_eq]
    split_ifs with h
    · rw [ih, h]; simp
    · rw [ONote.repr, repr_ofNat, ih, Nat.toPNat'_coe, ite_eq_left (Nat.pos_of_ne_zero h)]

lemma hsigma_shapeAux (N : ℕ) (c : Struk) :
    hsigma (shapeAux N c) = (Finset.range N).sup fun d => if c d = 0 then 0 else d + c d := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [shapeAux, Finset.range_add_one, Finset.sup_insert]
    split_ifs with h
    · simp [ih]
    · rw [hsigma_oadd, hsigma_ofNat, ih, Nat.toPNat'_coe, ite_eq_left (Nat.pos_of_ne_zero h)]

lemma sigma_eq_sup_range {N : ℕ} {c : Struk} (hc : c.support ⊆ Finset.range N) :
    sigma c = (Finset.range N).sup fun d => if c d = 0 then 0 else d + c d := by
  apply le_antisymm
  · refine Finset.sup_le fun d hd => ?_
    have := Finset.le_sup (f := fun d => if c d = 0 then 0 else d + c d) (hc hd)
    rwa [ite_eq_right (Finsupp.mem_support_iff.mp hd)] at this
  · refine Finset.sup_le fun d _ => ?_
    split_ifs with h
    · exact Nat.zero_le _
    · exact Finset.le_sup (f := fun d => d + c d) (Finsupp.mem_support_iff.mpr h)

/-- The embedding of shapes `c` (the ordinals `∑ ω^d · c_d < ω^ω`) into the notations. -/
def ofShape (c : Struk) : NONote :=
  ⟨shapeAux (c.support.sup id + 1) c, ⟨⟨_, shapeAux_nfBelow _ _⟩⟩⟩

/-- The embedding denotes the ordinal of the shape. -/
theorem repr_ofShape (c : Struk) : NONote.repr (ofShape c) = Basen.toOrd c :=
  repr_shapeAux _ _

/-- **The hereditary norm extends the old norm:** `σ(ofShape c) = sigma c`. -/
theorem nsigma_ofShape (c : Struk) : nsigma (ofShape c) = sigma c := by
  rw [nsigma, ofShape, hsigma_shapeAux, sigma_eq_sup_range (Basen.support_subset_range_sup c)]

/-- **The embedding is order-preserving** for the shape order. -/
theorem ofShape_lt_ofShape_iff {c c' : Struk} : ofShape c < ofShape c' ↔ Basen.shapeLt c c' := by
  change NONote.repr (ofShape c) < NONote.repr (ofShape c') ↔ _
  rw [repr_ofShape, repr_ofShape]
  exact Basen.toOrd_lt_toOrd_iff

theorem ofShape_injective : Function.Injective ofShape := fun c c' h =>
  Basen.toOrd_injective (by rw [← repr_ofShape, ← repr_ofShape, h])

/-- The old horizon `H_n` sits inside the ball `B_n`. -/
lemma ofShape_mem_ball {c : Struk} {n : ℕ} (h : sigma c ≤ n) : ofShape c ∈ ball n := by
  rw [mem_ball, nsigma_ofShape]; exact h

/-! ### Counting the balls -/

/-- Every finitely supported choice of coefficients on normal-form exponents is realised by a
normal form (sort the exponents decreasingly). -/
lemma exists_of_coeffs (S : Finset NONote) (g : NONote → ℕ) (m : ℕ)
    (hg : ∀ y ∈ S, g y ≠ 0 → nsigma y + g y ≤ m) :
    ∃ o : ONote, (∀ b, (∀ y ∈ S, NONote.repr y < b) → NFBelow o b) ∧
      (∀ y : NONote, coeff o y.1 = if y ∈ S then g y else 0) ∧ hsigma o ≤ m := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0, fun _ _ => NFBelow.zero, fun y => by simp, Nat.zero_le _⟩
  | insert a s has ih =>
    obtain ⟨o, hb, hc, hs⟩ := ih fun y hy => hg y (Finset.mem_insert_of_mem hy)
    have ha : a ∉ s := fun h => lt_irrefl a (has a h)
    by_cases h0 : g a = 0
    · refine ⟨o, fun b hb' => hb b fun y hy => hb' y (Finset.mem_insert_of_mem hy),
        fun y => ?_, hs⟩
      rw [hc]
      by_cases hy : y = a
      · subst hy; simp [ha, h0]
      · simp [hy]
    · refine ⟨.oadd a.1 (g a).toPNat' o, fun b hb' => ?_, fun y => ?_, ?_⟩
      · exact NFBelow.oadd a.2 (hb _ fun y hy => has y hy)
          (hb' a (Finset.mem_insert_self _ _))
      · rw [coeff_oadd, hc]
        by_cases hy : y = a
        · subst hy
          simp [Nat.toPNat'_coe, Nat.pos_of_ne_zero h0]
        · have : y.1 ≠ a.1 := fun h => hy (Subtype.ext h)
          simp [this, hy]
      · rw [hsigma_oadd, Nat.toPNat'_coe, ite_eq_left (Nat.pos_of_ne_zero h0)]
        exact max_le (hg a (Finset.mem_insert_self _ _) h0) hs

/-- **Size of the balls:** `|B_{k+1}| = ∏_{e ∈ B_k} (k + 2 - σ(e))` — an element of `B_{k+1}`
is exactly a choice of a coefficient `c_e ≤ k + 1 - σ(e)` for every exponent `e ∈ B_k`. -/
theorem ncard_ball_succ (k : ℕ) :
    (ball (k + 1)).ncard = ∏ e ∈ (ball_finite k).toFinset, (k + 2 - nsigma e) := by
  set E := (ball_finite k).toFinset with hE
  have memE : ∀ {y : NONote}, y ∈ E ↔ nsigma y ≤ k := fun {y} => by
    rw [hE, Set.Finite.mem_toFinset]; rfl
  let F : NONote → (E → ℕ) := fun o y => coeff o.1 y.1.1
  let box : Finset (E → ℕ) := Fintype.piFinset fun y => Finset.range (k + 2 - nsigma y.1)
  -- nonzero coefficients of elements of `B_{k+1}` sit at exponents in `B_k`
  have hout : ∀ o ∈ ball (k + 1), ∀ x, coeff o.1 x ≠ 0 →
      ∃ y : NONote, y.1 = x ∧ y ∈ E ∧ nsigma y + coeff o.1 x ≤ k + 1 := by
    intro o ho x hx
    obtain ⟨hnf, hle⟩ := coeff_bound o.2 hx
    have := mem_ball.mp ho; unfold nsigma at this
    exact ⟨⟨x, hnf⟩, rfl, memE.mpr (by show hsigma x ≤ k; omega), by show hsigma x + _ ≤ _; omega⟩
  have hinj : Set.InjOn F (ball (k + 1)) := by
    intro o₁ h₁ o₂ h₂ he
    refine Subtype.ext (eq_of_coeff o₁.2 o₂.2 fun x => ?_)
    by_cases hx : ∃ y : NONote, y.1 = x ∧ y ∈ E
    · obtain ⟨y, rfl, hy⟩ := hx
      exact congrFun he ⟨y, hy⟩
    · have z : ∀ o ∈ ball (k + 1), coeff o.1 x = 0 := fun o ho => by
        by_contra hne
        obtain ⟨y, h1, h2, -⟩ := hout o ho x hne
        exact hx ⟨y, h1, h2⟩
      rw [z _ h₁, z _ h₂]
  have himg : F '' ball (k + 1) = ↑box := by
    ext g
    simp only [Set.mem_image, Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨o, ho, rfl⟩ y
      by_cases hc : coeff o.1 y.1.1 = 0
      · have := memE.mp y.2
        simp only [F, hc]; omega
      · obtain ⟨y', h1, -, h3⟩ := hout o ho _ hc
        have : y' = y.1 := Subtype.ext h1
        subst this
        have := memE.mp y.2
        simp only [F]; omega
    · intro hg
      let g' : NONote → ℕ := fun y => if h : y ∈ E then g ⟨y, h⟩ else 0
      obtain ⟨o, hb, hc, hs⟩ := exists_of_coeffs E g' (k + 1) fun y hy _ => by
        have h1 : g ⟨y, hy⟩ < k + 2 - nsigma y := hg ⟨y, hy⟩
        have := memE.mp hy
        rw [show g' y = g ⟨y, hy⟩ from dite_eq_left hy]; omega
      have hnf : ONote.NF o :=
        ⟨⟨_, hb (Order.succ (E.sup NONote.repr)) fun _ hy =>
          Order.lt_succ_of_le (Finset.le_sup hy)⟩⟩
      refine ⟨⟨o, hnf⟩, hs, funext fun y => ?_⟩
      show coeff o y.1.1 = g y
      rw [hc, ite_eq_left y.2]
      exact dite_eq_left y.2
  rw [← hinj.ncard_image, himg, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp only [Finset.card_range]
  exact Finset.prod_coe_sort E fun y => k + 2 - nsigma y

/-! ### The first balls explicitly -/

lemma NONote_eq_iff {x y : NONote} : x = y ↔ x.1 = y.1 := Subtype.ext_iff

lemma eq_of_hsigma_le_one {o : ONote} (h : NF o) (hs : hsigma o ≤ 1) :
    o = 0 ∨ o = ONote.ofNat 1 := by
  cases o with
  | zero => left; rfl
  | oadd e n a =>
    right
    simp only [hsigma_oadd, max_le_iff] at hs
    have hn := n.pos
    obtain rfl := eq_zero_of_hsigma_eq_zero (by omega : hsigma e = 0)
    obtain rfl := h.zero_of_zero rfl
    obtain rfl : n = 1 := PNat.coe_eq_one_iff.mp (by omega)
    rfl

/-- `B_1 = {0, 1}`. -/
theorem ball_one : ball 1 = {0, NONote.ofNat 1} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_ball, nsigma]
  constructor
  · intro hs
    rcases eq_of_hsigma_le_one x.2 hs with h | h
    · exact Or.inl (NONote_eq_iff.mpr h)
    · exact Or.inr (NONote_eq_iff.mpr h)
  · rintro (rfl | rfl) <;> decide

/-- `ω · 1 + n` as a normal form. -/
def omegaAdd (n : ℕ) : NONote := ⟨.oadd 1 1 (ONote.ofNat n), NF.oadd nf_one 1 (by
  rw [repr_one, Nat.cast_one]; exact nfBelow_ofNat n)⟩

lemma eq_of_hsigma_le_two {o : ONote} (h : NF o) (hs : hsigma o ≤ 2) :
    o = 0 ∨ o = ONote.ofNat 1 ∨ o = ONote.ofNat 2 ∨
      o = (omegaAdd 0).1 ∨ o = (omegaAdd 1).1 ∨ o = (omegaAdd 2).1 := by
  cases o with
  | zero => left; rfl
  | oadd e n a =>
    right
    simp only [hsigma_oadd, max_le_iff] at hs
    have hn := n.pos
    rcases eq_of_hsigma_le_one h.fst (by omega) with rfl | rfl
    · -- exponent `0`: a natural number
      obtain rfl := h.zero_of_zero rfl
      simp only [hsigma_zero, Nat.zero_add] at hs
      rcases (by omega : (n : ℕ) = 1 ∨ (n : ℕ) = 2) with h1 | h1
      · obtain rfl : n = 1 := PNat.coe_eq_one_iff.mp h1
        left; rfl
      · obtain rfl : n = 2 := PNat.eq (by simpa using h1)
        right; left; rfl
    · -- exponent `1`: `ω + a` with `a` natural
      simp only [ONote.ofNat_succ, hsigma_oadd, hsigma_zero] at hs
      obtain rfl : n = 1 := PNat.coe_eq_one_iff.mp (by simp at hs; omega)
      have hb := h.snd'
      cases a with
      | zero => right; right; left; rfl
      | oadd e' m a' =>
        have he' : ONote.repr e' = 0 := by
          have := hb.lt
          simp only [ONote.ofNat_succ, ONote.repr] at this
          simpa using this
        have : e' = 0 := by
          have := hb.fst
          exact repr_inj.mp (by rw [he']; rfl)
        subst this
        obtain rfl := h.snd.zero_of_zero rfl
        simp only [hsigma_oadd, hsigma_zero, Nat.zero_add] at hs
        have := m.pos
        rcases (by omega : (m : ℕ) = 1 ∨ (m : ℕ) = 2) with h1 | h1
        · obtain rfl : m = 1 := PNat.coe_eq_one_iff.mp h1
          right; right; right; left; rfl
        · obtain rfl : m = 2 := PNat.eq (by simpa using h1)
          right; right; right; right; rfl

/-- `B_2 = {0, 1, 2, ω, ω + 1, ω + 2}`. -/
theorem ball_two : ball 2 =
    {0, NONote.ofNat 1, NONote.ofNat 2, omegaAdd 0, omegaAdd 1, omegaAdd 2} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_ball, nsigma]
  constructor
  · intro hs
    simp only [NONote_eq_iff]
    exact eq_of_hsigma_le_two x.2 hs
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

lemma toFinset_ball_zero : (ball_finite 0).toFinset = {0} := by
  ext; simp [ball_zero]

lemma toFinset_ball_one : (ball_finite 1).toFinset = {0, NONote.ofNat 1} := by
  ext; simp [ball_one]

lemma toFinset_ball_two : (ball_finite 2).toFinset =
    {0, NONote.ofNat 1, NONote.ofNat 2, omegaAdd 0, omegaAdd 1, omegaAdd 2} := by
  ext; simp [ball_two]

/-- `|B_0| = 1`. -/
theorem ncard_ball_zero : (ball 0).ncard = 1 := by
  rw [ball_zero, Set.ncard_singleton]

/-- `|B_1| = 2`. -/
theorem ncard_ball_one : (ball 1).ncard = 2 := by
  rw [ncard_ball_succ, toFinset_ball_zero]; rfl

/-- `|B_2| = 6`. -/
theorem ncard_ball_two : (ball 2).ncard = 6 := by
  rw [ncard_ball_succ, toFinset_ball_one]; decide

/-- `|B_3| = 192 = 4 · 3 · 2⁴`. -/
theorem ncard_ball_three : (ball 3).ncard = 192 := by
  rw [ncard_ball_succ, toFinset_ball_two]; decide

end Horimetrik.Erblich
