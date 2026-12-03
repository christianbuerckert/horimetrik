/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik.Basen

/-!
# Shapes as ordinals below `ω^ω`, and Goodstein's theorem for mixed-radix systems

A shape `c` (coefficients `c_d`, `d` = distance from the right end) is read as the ordinal
`∑_d ω^d · c_d`. Two shapes compare at the highest coefficient in which they differ
(`shapeLt`); this is Mathlib's colexicographic order on `ℕ →₀ ℕ`, a well-founded strict
total order.

Results, for every base sequence `b`:
* `shapeLt` is a strict total order (`shapeLt_irrefl`, `shapeLt_trans`, `shapeLt_trichotomy`,
  instance `IsStrictTotalOrder`) and well-founded (`shapeLt_wellFounded`);
* on shapes representable in `H_n^b`, the value order is the shape order
  (`evb_lt_evb_iff`);
* every value below `B_n` is represented (`exists_evb_eq`), so `V_n` is a bijection of the
  representable shapes onto `{0, …, B_n - 1}` (`equivFin`, `card_representable`);
* the value is the counting function of the shape order: `V_n(c)` is the number of
  representable shapes below `c` (`equivLt`, `ncard_shapeLt`);
* **Goodstein's theorem** for monotone base sequences (`b_j ≤ b_{j+1}`): raise the horizon
  with the same shape, subtract one, represent anew; every such sequence reaches the shape `0`
  (`goodstein`), in particular for the factorial system (`goodstein_fak`);
* the map `c ↦ ∑ ω^d · c_d` into Mathlib's `Ordinal` is an order embedding with image below
  `ω^ω` (`toOrd_lt_toOrd_iff`, `toOrd_injective`, `toOrd_lt_omega0_opow_omega0`).
-/

namespace Horimetrik.Basen

variable {b : Basis}

/-! ### The shape order -/

/-- The shape order: `c < c'` iff at the highest index `d` where they differ, `c_d < c'_d`.
This is the order of the ordinals `∑ ω^d · c_d`. -/
def shapeLt (c c' : Struk) : Prop := ∃ d, c d < c' d ∧ ∀ e, d < e → c e = c' e

/-- The shape order is Mathlib's colexicographic order on `ℕ →₀ ℕ`. -/
lemma shapeLt_iff_colex {c c' : Struk} : shapeLt c c' ↔ toColex c < toColex c' := by
  rw [Finsupp.Colex.lt_iff]
  exact exists_congr fun d => and_comm

/-- The shape order is well-founded (`Finsupp.Colex.wellFoundedLT`). -/
theorem shapeLt_wellFounded : WellFounded shapeLt := by
  have := (wellFounded_lt (α := Colex Struk))
  exact (InvImage.wf toColex this).mono fun _ _ h => shapeLt_iff_colex.mp h

lemma shapeLt_irrefl (c : Struk) : ¬ shapeLt c c := fun h =>
  lt_irrefl (toColex c) (shapeLt_iff_colex.mp h)

lemma shapeLt_trans {c c' c'' : Struk} (h : shapeLt c c') (h' : shapeLt c' c'') :
    shapeLt c c'' :=
  shapeLt_iff_colex.mpr ((shapeLt_iff_colex.mp h).trans (shapeLt_iff_colex.mp h'))

lemma shapeLt_asymm {c c' : Struk} (h : shapeLt c c') : ¬ shapeLt c' c := fun h' =>
  shapeLt_irrefl c (shapeLt_trans h h')

lemma shapeLt_trichotomy (c c' : Struk) : shapeLt c c' ∨ c = c' ∨ shapeLt c' c := by
  rcases lt_trichotomy (toColex c) (toColex c') with h | h | h
  · exact Or.inl (shapeLt_iff_colex.mpr h)
  · exact Or.inr (Or.inl (toColex_inj.mp h))
  · exact Or.inr (Or.inr (shapeLt_iff_colex.mpr h))

instance : IsStrictTotalOrder Struk shapeLt where
  irrefl := shapeLt_irrefl
  trans _ _ _ := shapeLt_trans
  trichotomous c c' h h' := by
    rcases shapeLt_trichotomy c c' with h1 | h1 | h1
    exacts [absurd h1 h, h1, absurd h1 h']

/-! ### Value order = shape order -/

/-- Comparing shapes by their tails first, then by the last digit. -/
lemma shapeLt_iff_tail {c c' : Struk} :
    shapeLt c c' ↔ shapeLt (tail c) (tail c') ∨ (tail c = tail c' ∧ c 0 < c' 0) := by
  constructor
  · rintro ⟨d, hd, he⟩
    rcases d with _ | d
    · refine Or.inr ⟨?_, hd⟩
      ext e
      simpa using he (e + 1) (by omega)
    · exact Or.inl ⟨d, by simpa using hd, fun e h => by simpa using he (e + 1) (by omega)⟩
  · rintro (⟨d, hd, he⟩ | ⟨ht, h0⟩)
    · refine ⟨d + 1, by simpa using hd, fun e h => ?_⟩
      obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simpa using he e (by omega)
    · refine ⟨0, h0, fun e h => ?_⟩
      obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simpa using congrArg (· e) ht

/-- Comparison of two-digit numbers `a + B t` with digits `a, a' < B`. -/
lemma add_mul_lt_iff {B a a' t t' : ℕ} (ha : a < B) (ha' : a' < B) :
    a + B * t < a' + B * t' ↔ t < t' ∨ (t = t' ∧ a < a') := by
  constructor
  · intro h
    rcases lt_trichotomy t t' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · have : B * (t' + 1) ≤ B * t := Nat.mul_le_mul_left _ h1
      rw [mul_add, mul_one] at this
      omega
  · rintro (h1 | ⟨rfl, h1⟩)
    · have : B * (t + 1) ≤ B * t' := Nat.mul_le_mul_left _ h1
      rw [mul_add, mul_one] at this
      omega
    · omega

/-- **Value order = shape order**, for every base sequence: on shapes representable in
`H_n^b`, the value `V_n` compares like the ordinal `∑ ω^d · c_d`. -/
theorem evb_lt_evb_iff {n : ℕ} {c c' : Struk} (hc : Representable b n c)
    (hc' : Representable b n c') : evb b n c < evb b n c' ↔ shapeLt c c' := by
  induction n generalizing c c' with
  | zero =>
    rw [representable_zero hc, representable_zero hc']
    exact iff_of_false (lt_irrefl _) (shapeLt_irrefl _)
  | succ n ih =>
    rw [evb_succ, evb_succ n c', add_mul_lt_iff (coeff_zero_lt hc) (coeff_zero_lt hc'),
      shapeLt_iff_tail, ih (representable_tail hc) (representable_tail hc')]
    refine or_congr Iff.rfl (and_congr ⟨fun h => ?_, fun h => by rw [h]⟩ Iff.rfl)
    exact eq_of_evb_eq (representable_tail hc) (representable_tail hc') h

/-! ### Existence of the representation -/

/-- Prepending a last digit: `(cons a t)_0 = a`, `(cons a t)_{d+1} = t_d`. -/
noncomputable def cons (a : ℕ) (t : Struk) : Struk :=
  Finsupp.single 0 a + Finsupp.embDomain ⟨(· + 1), add_left_injective 1⟩ t

@[simp] lemma cons_apply_zero (a : ℕ) (t : Struk) : cons a t 0 = a := by
  simp [cons, Finsupp.embDomain_of_notMem_range]

@[simp] lemma cons_apply_succ (a : ℕ) (t : Struk) (d : ℕ) : cons a t (d + 1) = t d := by
  have := Finsupp.embDomain_apply_self (⟨(· + 1), add_left_injective 1⟩ : ℕ ↪ ℕ) t d
  simp only [Function.Embedding.coeFn_mk] at this
  simp [cons, this]

@[simp] lemma tail_cons (a : ℕ) (t : Struk) : tail (cons a t) = t := by
  ext d; simp

/-- **Existence of the representation**: every value below `B_n` is the value of a shape
representable in `H_n^b`. -/
theorem exists_evb_eq {n v : ℕ} (hv : v < size b n) :
    ∃ c, Representable b n c ∧ evb b n c = v := by
  induction n generalizing v with
  | zero => exact ⟨0, fun d h => absurd rfl h, by simp at hv ⊢; omega⟩
  | succ n ih =>
    have hB : 0 < b (n + 1) := by have := b.two_le (n + 1) (by omega); omega
    rw [size_succ, mul_comm] at hv
    obtain ⟨t, ht, htv⟩ := ih (v := v / b (n + 1)) (Nat.div_lt_of_lt_mul hv)
    refine ⟨cons (v % b (n + 1)) t, fun d hd => ?_, ?_⟩
    · rcases d with _ | d
      · exact ⟨by omega, by simpa using Nat.mod_lt v hB⟩
      · rw [cons_apply_succ] at hd ⊢
        have := ht d hd
        exact ⟨by omega, by rw [show n + 1 - (d + 1) = n - d by omega]; exact this.2⟩
    · rw [evb_succ, tail_cons, htv, cons_apply_zero, Nat.mod_add_div]

/-! ### The value counts the smaller shapes -/

/-- `V_n` is a bijection from the shapes representable in `H_n^b` onto `{0, …, B_n - 1}`. -/
noncomputable def equivFin (b : Basis) (n : ℕ) : {c // Representable b n c} ≃ Fin (size b n) :=
  Equiv.ofBijective (fun c => ⟨evb b n c.1, evb_lt_size c.2⟩)
    ⟨fun c c' h => Subtype.ext (eq_of_evb_eq c.2 c'.2 (congrArg Fin.val h)),
      fun v => by
        obtain ⟨c, hc, hv⟩ := exists_evb_eq v.2
        exact ⟨⟨c, hc⟩, Fin.ext hv⟩⟩

@[simp] lemma equivFin_apply_val (n : ℕ) (c : {c // Representable b n c}) :
    (equivFin b n c : ℕ) = evb b n c.1 := rfl

/-- `H_n^b` has `B_n` elements. -/
theorem card_representable (n : ℕ) : Nat.card {c // Representable b n c} = size b n := by
  rw [Nat.card_congr (equivFin b n), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `V_n` restricted to the shapes below `c` is a bijection onto `{0, …, V_n(c) - 1}`. -/
noncomputable def equivLt {n : ℕ} {c : Struk} (hc : Representable b n c) :
    {c' // Representable b n c' ∧ shapeLt c' c} ≃ Fin (evb b n c) :=
  Equiv.ofBijective (fun c' => ⟨evb b n c'.1, (evb_lt_evb_iff c'.2.1 hc).mpr c'.2.2⟩)
    ⟨fun c' c'' h => Subtype.ext (eq_of_evb_eq c'.2.1 c''.2.1 (congrArg Fin.val h)),
      fun v => by
        obtain ⟨c', hc', hv⟩ := exists_evb_eq (v.2.trans (evb_lt_size hc))
        exact ⟨⟨c', hc', (evb_lt_evb_iff hc' hc).mp (hv ▸ v.2)⟩, Fin.ext hv⟩⟩

@[simp] lemma equivLt_apply_val {n : ℕ} {c : Struk} (hc : Representable b n c)
    (c' : {c' // Representable b n c' ∧ shapeLt c' c}) :
    (equivLt hc c' : ℕ) = evb b n c'.1 := rfl

/-- **The value is the counting function of the shape order:** `V_n(c)` is the number of
shapes representable in `H_n^b` that lie below `c` in the shape order. -/
theorem ncard_shapeLt {n : ℕ} {c : Struk} (hc : Representable b n c) :
    {c' | Representable b n c' ∧ shapeLt c' c}.ncard = evb b n c := by
  rw [← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_congr (equivLt hc),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Goodstein's theorem for monotone base sequences -/

/-- A base sequence is monotone if `b_j ≤ b_{j+1}` for all `j ≥ 1`. -/
def Basis.Mono (b : Basis) : Prop := ∀ j, 1 ≤ j → b j ≤ b (j + 1)

/-- **Leading zero:** for a monotone base sequence, a shape representable in `H_n^b` is also
representable in `H_{n+1}^b`. -/
lemma Representable.succ (hb : b.Mono) {n : ℕ} {c : Struk} (h : Representable b n c) :
    Representable b (n + 1) c := fun d hd => by
  obtain ⟨h1, h2⟩ := h d hd
  refine ⟨by omega, ?_⟩
  rw [show n + 1 - d = n - d + 1 by omega]
  exact h2.trans_le (hb _ (by omega))

lemma evb_pos {n : ℕ} {c : Struk} (h : Representable b n c) (hc : c ≠ 0) : 0 < evb b n c := by
  refine Nat.pos_of_ne_zero fun h0 => hc ?_
  exact eq_of_evb_eq h (fun d hd => absurd rfl hd) (by rw [h0, evb_zero])

/-- The shape of a Goodstein step: `V_{n+1}(c) - 1`, represented in `H_{n+1}^b`. -/
lemma exists_goodstein (hb : b.Mono) (x : HB b) :
    ∃ c, Representable b (x.n + 1) c ∧ evb b (x.n + 1) c = evb b (x.n + 1) x.c - 1 :=
  exists_evb_eq (lt_of_le_of_lt (Nat.sub_le _ _) (evb_lt_size (x.valid.succ hb)))

/-- **Goodstein step:** raise the horizon by one with the same shape, subtract one from the
value and represent the result in the new horizon. The zero shape is a fixed point. -/
noncomputable def goodsteinStep (hb : b.Mono) (x : HB b) : HB b :=
  if x.c = 0 then x else
    ⟨x.n + 1, (exists_goodstein hb x).choose, (exists_goodstein hb x).choose_spec.1⟩

lemma goodsteinStep_of_eq_zero (hb : b.Mono) {x : HB b} (h : x.c = 0) :
    goodsteinStep hb x = x := by
  simp [goodsteinStep, h]

lemma goodsteinStep_n (hb : b.Mono) {x : HB b} (h : x.c ≠ 0) :
    (goodsteinStep hb x).n = x.n + 1 := by
  simp [goodsteinStep, h]

lemma goodsteinStep_val (hb : b.Mono) {x : HB b} (h : x.c ≠ 0) :
    (goodsteinStep hb x).val = evb b (x.n + 1) x.c - 1 := by
  simp only [goodsteinStep, h, ite_false]
  exact (exists_goodstein hb x).choose_spec.2

/-- Every Goodstein step on a nonzero shape descends in the shape order. -/
theorem goodsteinStep_shapeLt (hb : b.Mono) {x : HB b} (h : x.c ≠ 0) :
    shapeLt (goodsteinStep hb x).c x.c := by
  have hv := goodsteinStep_val hb h
  have hn := goodsteinStep_n hb h
  have hval := (goodsteinStep hb x).valid
  have hx := x.valid.succ hb
  rw [HB.val, hn] at hv
  rw [hn] at hval
  refine (evb_lt_evb_iff hval hx).mp ?_
  have := evb_pos hx h
  omega

/-- **Goodstein's theorem** for every monotone base sequence: every Goodstein sequence
reaches the shape `0` after finitely many steps. -/
theorem goodstein (hb : b.Mono) (x : HB b) : ∃ k, ((goodsteinStep hb)^[k] x).c = 0 := by
  suffices ∀ c, ∀ x : HB b, x.c = c → ∃ k, ((goodsteinStep hb)^[k] x).c = 0 from
    this x.c x rfl
  intro c
  induction c using shapeLt_wellFounded.induction with
  | _ c ih =>
    intro x hx
    by_cases h : x.c = 0
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := ih _ (hx ▸ goodsteinStep_shapeLt hb h) _ rfl
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/-- The factorial system is monotone. -/
lemma Basis.fak_mono : Basis.fak.Mono := fun j _ => by simp

/-- **Goodstein's theorem for the factorial system** `b_j = j + 1`. -/
theorem goodstein_fak (x : HB Basis.fak) :
    ∃ k, ((goodsteinStep Basis.fak_mono)^[k] x).c = 0 :=
  goodstein Basis.fak_mono x

/-! ### Shapes as ordinals below `ω^ω` -/

section Ordinal

open Ordinal

/-- Horner form of `∑_{d < N} ω^d · c_d`: `ordAux (N+1) c = ω · ordAux N (tail c) + c_0`. -/
noncomputable def ordAux : ℕ → Struk → Ordinal.{0}
  | 0, _ => 0
  | N + 1, c => ω * ordAux N (tail c) + c 0

/-- The ordinal `∑_d ω^d · c_d` (highest power first) of a shape. -/
noncomputable def toOrd (c : Struk) : Ordinal.{0} := ordAux (c.support.sup id + 1) c

lemma omega0_mul_opow (N : ℕ) :
    ω * ω ^ (N : Ordinal.{0}) = ω ^ ((N + 1 : ℕ) : Ordinal.{0}) := by
  rw [Nat.add_comm N 1, Nat.cast_add, Nat.cast_one, opow_add, opow_one]

/-- `ordAux (N+1) c = ω^N · c_N + ordAux N c`, i.e.
`ordAux N c = ω^{N-1} · c_{N-1} + ⋯ + ω · c_1 + c_0`. -/
lemma ordAux_succ_eq (N : ℕ) (c : Struk) :
    ordAux (N + 1) c = ω ^ (N : Ordinal) * c N + ordAux N c := by
  induction N generalizing c with
  | zero => simp [ordAux]
  | succ N ih =>
    rw [ordAux, ih, ordAux, mul_add, ← add_assoc, ← mul_assoc, tail_apply]
    rw [omega0_mul_opow]

lemma ordAux_lt (N : ℕ) (c : Struk) : ordAux N c < ω ^ (N : Ordinal) := by
  induction N generalizing c with
  | zero => simp [ordAux]
  | succ N ih =>
    calc ω * ordAux N (tail c) + c 0 < ω * ordAux N (tail c) + ω :=
          add_lt_add_right (natCast_lt_omega0 _) _
      _ = ω * (ordAux N (tail c) + 1) := by rw [mul_add, mul_one]
      _ ≤ ω * ω ^ (N : Ordinal) := mul_le_mul_right (Order.add_one_le_of_lt (ih _)) _
      _ = ω ^ ((N + 1 : ℕ) : Ordinal) := omega0_mul_opow N

lemma ordAux_eq_of_le {N M : ℕ} {c : Struk} (hc : c.support ⊆ Finset.range N) (h : N ≤ M) :
    ordAux M c = ordAux N c := by
  induction N generalizing c M with
  | zero =>
    have : c = 0 := by
      ext d; by_contra hd
      simpa using hc (Finsupp.mem_support_iff.mpr hd)
    subst this
    have ht : tail (0 : Struk) = 0 := by ext; simp
    induction M with
    | zero => rfl
    | succ M ih => simp [ordAux, ht, ih (Nat.zero_le _)]
  | succ N ih =>
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have ht : (tail c).support ⊆ Finset.range N := fun d hd => by
      have := hc (show d + 1 ∈ c.support by simpa using hd)
      simp only [Finset.mem_range] at this ⊢; omega
    rw [ordAux, ordAux, ih ht (by omega)]

lemma toOrd_eq {N : ℕ} {c : Struk} (hc : c.support ⊆ Finset.range N) :
    toOrd c = ordAux N c := by
  rw [toOrd, ← ordAux_eq_of_le (support_subset_range_sup c) (le_max_left _ N),
    ordAux_eq_of_le hc (le_max_right _ N)]

/-- Comparison of `ω · t + a` with natural `a`. -/
lemma omega0_mul_add_lt_iff {a a' : ℕ} {t t' : Ordinal.{0}} :
    ω * t + a < ω * t' + a' ↔ t < t' ∨ (t = t' ∧ a < a') := by
  have key : ∀ {a a' : ℕ} {t t' : Ordinal.{0}}, t < t' → ω * t + a < ω * t' + a' := by
    intro a a' t t' h
    calc ω * t + a < ω * t + ω := add_lt_add_right (natCast_lt_omega0 _) _
      _ = ω * (t + 1) := by rw [mul_add, mul_one]
      _ ≤ ω * t' := mul_le_mul_right (Order.add_one_le_of_lt h) _
      _ ≤ ω * t' + a' := le_self_add
  constructor
  · intro h
    rcases lt_trichotomy t t' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by exact_mod_cast (add_lt_add_iff_left _).mp h⟩
    · exact absurd (key h1) (lt_asymm h)
  · rintro (h1 | ⟨rfl, h1⟩)
    · exact key h1
    · exact add_lt_add_right (by exact_mod_cast h1) _

lemma ordAux_lt_iff {N : ℕ} {c c' : Struk} (hc : c.support ⊆ Finset.range N)
    (hc' : c'.support ⊆ Finset.range N) : ordAux N c < ordAux N c' ↔ shapeLt c c' := by
  induction N generalizing c c' with
  | zero =>
    have h0 : ∀ {c : Struk}, c.support ⊆ Finset.range 0 → c = 0 := fun {c} hc => by
      ext d; by_contra hd
      simpa using hc (Finsupp.mem_support_iff.mpr hd)
    rw [h0 hc, h0 hc']
    exact iff_of_false (lt_irrefl _) (shapeLt_irrefl _)
  | succ N ih =>
    have ht : ∀ {c : Struk}, c.support ⊆ Finset.range (N + 1) →
        (tail c).support ⊆ Finset.range N := fun {c} hc d hd => by
      have := hc (show d + 1 ∈ c.support by simpa using hd)
      simp only [Finset.mem_range] at this ⊢; omega
    rw [ordAux, ordAux, omega0_mul_add_lt_iff, shapeLt_iff_tail, ih (ht hc) (ht hc')]
    refine or_congr Iff.rfl (and_congr ⟨fun h => ?_, fun h => by rw [h]⟩ Iff.rfl)
    by_contra hne
    rcases shapeLt_trichotomy (tail c) (tail c') with h1 | h1 | h1
    · exact (lt_irrefl _) (h ▸ (ih (ht hc) (ht hc')).mpr h1)
    · exact hne h1
    · exact (lt_irrefl _) (h ▸ (ih (ht hc') (ht hc)).mpr h1)

/-- **The shape order is the order of the ordinals `∑ ω^d · c_d`:** `toOrd` is an order
embedding of `(Struk, shapeLt)` into the ordinals. -/
theorem toOrd_lt_toOrd_iff {c c' : Struk} : toOrd c < toOrd c' ↔ shapeLt c c' := by
  set N := max (c.support.sup id + 1) (c'.support.sup id + 1)
  have hc : c.support ⊆ Finset.range N :=
    (support_subset_range_sup c).trans (Finset.range_mono (le_max_left _ _))
  have hc' : c'.support ⊆ Finset.range N :=
    (support_subset_range_sup c').trans (Finset.range_mono (le_max_right _ _))
  rw [toOrd_eq hc, toOrd_eq hc', ordAux_lt_iff hc hc']

lemma toOrd_injective : Function.Injective toOrd := fun c c' h => by
  rcases shapeLt_trichotomy c c' with h1 | h1 | h1
  · exact absurd (toOrd_lt_toOrd_iff.mpr h1) (h ▸ lt_irrefl _)
  · exact h1
  · exact absurd (toOrd_lt_toOrd_iff.mpr h1) (h ▸ lt_irrefl _)

/-- … and every shape lies below `ω^ω`. -/
theorem toOrd_lt_omega0_opow_omega0 (c : Struk) : toOrd c < ω ^ ω :=
  (ordAux_lt _ c).trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _))

end Ordinal

end Horimetrik.Basen
