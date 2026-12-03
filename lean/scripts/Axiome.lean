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

-- Seitentreue (S18, S31)
#print axioms side_fidelity_A
#print axioms side_fidelity_B
#print axioms side_fidelity_B_noncomm

-- Trilogie (S29, S30)
#print axioms not_exists_fracCarriedAdd
#print axioms side_fidelity_value_frac
#print axioms side_fidelity_struct_frac

-- Inversionsfolgen (S44)
#print axioms toInvSeq_bijective
#print axioms lehmer_bijective
#print axioms card_sigma_le
#print axioms card_sigma_eq
#print axioms sigma_eq_inv_stat
