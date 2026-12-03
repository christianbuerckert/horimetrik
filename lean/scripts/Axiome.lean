/-
Copyright (c) 2026 Christian Felix Bürckert. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Christian Felix Bürckert, Claude (Anthropic)
-/
import Horimetrik

/-!
Prints the axioms every main theorem depends on. Expected for each:
`[propext, Classical.choice, Quot.sound]` — the standard axioms of Lean/Mathlib,
no `sorryAx`, nothing project-specific.

Run: `lake env lean scripts/Axiome.lean`
-/

open Horimetrik

-- Codierung (S1, S2, S4)
#print axioms card_H
#print axioms V_bijective
#print axioms V_eq_ev
#print axioms representable_iff
#print axioms V_snoc
#print axioms exists_encode
#print axioms eq_of_ev_eq
#print axioms ev_injective
#print axioms const_of_one_point

-- Halbringe (S3, S11, S15, S16)
#print axioms descFactorial_mul
#print axioms exists_ev_mul
#print axioms sigma_le_sigma_add_left
#print axioms HoriV.left_distrib
#print axioms HoriV.mul_one_eq_KV
#print axioms HoriV.no_one
#print axioms Hori.left_distrib
#print axioms Hori.boxtimes_one_eq_KS
#print axioms Hori.KS_boxtimes
#print axioms Hori.no_one
#print axioms HoriV.range_fixV
#print axioms HoriV.fixV_mul
#print axioms Hori.range_fixS
#print axioms Struk.mul_eq

-- Seitentreue (S18, S31)
#print axioms side_fidelity_A
#print axioms side_fidelity_B
#print axioms side_fidelity_B_noncomm
#print axioms side_fidelity_B_two_instances
#print axioms side_fidelity_B_three_instances
#print axioms side_fidelity_B_pair

-- Trilogie (S29, S30)
#print axioms not_exists_fracCarriedAdd
#print axioms side_fidelity_value_frac
#print axioms side_fidelity_struct_frac
#print axioms side_fidelity_struct_frac_one_instance

-- Inversionsfolgen (S44)
#print axioms toInvSeq_bijective
#print axioms lehmer_bijective
#print axioms card_sigma_le
#print axioms card_sigma_eq
#print axioms sigma_eq_inv_stat
#print axioms permStat_eq
#print axioms permStat_eq_zero_iff
#print axioms card_permStat_eq

-- Koordinaten (S28, S47)
#print axioms Hori.toV_bijective
#print axioms Hori.frac_eq_digit_sum
#print axioms nonvacuous
#print axioms exactly_two_worlds

-- Basen (allgemeine Basisfolgen, S48 Punkt 1)
#print axioms Basen.eq_of_evb_eq
#print axioms Basen.evb_lt_size
#print axioms Basen.not_exists_fracCarriedAdd
#print axioms Basen.side_fidelity_B_two_instances
#print axioms Basen.side_fidelity_B_noncomm
#print axioms Basen.side_fidelity_struct_frac
#print axioms Basen.equivHori_val
#print axioms Basen.equivHori_size
#print axioms Basen.equivHori_frac
#print axioms Basen.equivHori_u

-- Ordnung (Gestalten als Ordinalzahlen unter ω^ω, Goodstein)
#print axioms Basen.shapeLt_wellFounded
#print axioms Basen.shapeLt_trichotomy
#print axioms Basen.shapeLt_trans
#print axioms Basen.evb_lt_evb_iff
#print axioms Basen.exists_evb_eq
#print axioms Basen.card_representable
#print axioms Basen.ncard_shapeLt
#print axioms Basen.goodsteinStep_shapeLt
#print axioms Basen.goodstein
#print axioms Basen.goodstein_fak
#print axioms Basen.toOrd_lt_toOrd_iff
#print axioms Basen.toOrd_lt_omega0_opow_omega0

-- Goodstein-Längen und Wachstum (S50, S53)
#print axioms Basen.goodsteinStep_c
#print axioms Basen.goodsteinLength_unit
#print axioms Basen.goodsteinLength_eq_iterGF
#print axioms Basen.gF_fak_one
#print axioms Basen.gF_fak_two
#print axioms Basen.ack_add_le_gF
#print axioms Basen.diagStart_val
#print axioms Basen.goodsteinLength_diagStart
#print axioms Basen.exists_lt_goodsteinLength
#print axioms Basen.not_nat_primrec_goodsteinLength
#print axioms Basen.gF_fak_lt_ack_three
#print axioms Basen.ack_add_le_gF_fak_lt_ack
#print axioms Basen.goodsteinLength_unit_lt_ack
#print axioms Basen.nat_primrec_gF_fak

-- Schwelle (S54), Hardy-Gesetze (S55), erbliche Norm (S56)
#print axioms Basen.goodsteinLength_le_evb
#print axioms Basen.goodsteinLength_log2_lt
#print axioms Basen.exists_primrec_bound_log2
#print axioms Basen.not_exists_primrec_bound_fak
#print axioms Basen.gEnd_limit
#print axioms Basen.goodsteinLength_eq_gEnd
#print axioms Basen.hardy_unique
#print axioms Erblich.ball_finite
#print axioms Erblich.ncard_ball_three
#print axioms Erblich.goodstein
#print axioms Erblich.nsigma_ofShape
#print axioms Erblich.ofShape_lt_ofShape_iff
#print axioms Basen.exists_primrec_bound_of_trap
#print axioms Basen.ack_pow_le_gF
#print axioms Basen.not_exists_primrec_bound_of_pow
#print axioms Basen.not_exists_primrec_bound_sqrt
