/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G029.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G029082P02U : Rat := ((545824946076874584421 : Rat) / 389284149374231645000)
def q11EdgeS004G029082P02LogArgument : Rat := ((423757296051513100769295484261901455905241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082P02AtanArgument : Rat := ((545824946076874584421 : Rat) / 354728662912500000000)
theorem q11EdgeS004G029082P02U_exact : q11EdgeS004G029082X - pinnedEdge 2 = q11EdgeS004G029082P02U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 32 - (16 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (545824946076874584421 : Int) * 389284149374231645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G029082X - pinnedEdge 2) = N3.frac (545824946076874584421) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082P02U = N3.frac (545824946076874584421) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (545824946076874584421 : Int) * 389284149374231645000 = (545824946076874584421 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X - pinnedEdge 2) = q11EdgeS004G029082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082P02LogArgument_exact : q11EdgeS004G029082P02U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082P02LogArgument := by
  have hBridge1 : q11EdgeS004G029082P02U = N3.frac (545824946076874584421) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545824946076874584421 : Int) * (545824946076874584421 : Int) * (151542148954019096045439534119406025000000 : Int) = (297924871759823047786639234261901455905241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082P02U * q11EdgeS004G029082P02U) = N3.frac (297924871759823047786639234261901455905241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02U ^ 2) = (q11EdgeS004G029082P02U * q11EdgeS004G029082P02U) := pow_two q11EdgeS004G029082P02U
  have hBridge8 : (q11EdgeS004G029082P02U ^ 2) = N3.frac (297924871759823047786639234261901455905241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((297924871759823047786639234261901455905241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (423757296051513100769295484261901455905241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082P02U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (423757296051513100769295484261901455905241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082P02LogArgument = N3.frac (423757296051513100769295484261901455905241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423757296051513100769295484261901455905241 : Int) * 151542148954019096045439534119406025000000 = (423757296051513100769295484261901455905241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082P02U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082P02AtanArgument_exact : q11EdgeS004G029082P02U / q11EdgeS004G029082Y = q11EdgeS004G029082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G029082P02U = N3.frac (545824946076874584421) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (545824946076874584421 : Int) * 77856829874846329 * (354728662912500000000 : Int) = (545824946076874584421 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082P02U / q11EdgeS004G029082Y) = N3.frac (545824946076874584421) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082P02AtanArgument = N3.frac (545824946076874584421) (354728662912500000000) := rfl
  have hInt10 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (545824946076874584421 : Int) * 354728662912500000000 = (545824946076874584421 : Int) * 354728662912500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082P02U / q11EdgeS004G029082Y) = q11EdgeS004G029082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082P02LogK : Int := 2
def q11EdgeS004G029082P02LogDown : Rat := ((384320531927 : Rat) / 549755813888)
def q11EdgeS004G029082P02LogUp : Rat := ((768641063855 : Rat) / 1099511627776)
def q11EdgeS004G029082P02LogY : Rat := ((-165435281961 : Rat) / 934076345815)
theorem q11EdgeS004G029082P02LogK_exact : logRed q11EdgeS004G029082P02LogArgument = q11EdgeS004G029082P02LogK := by
  have hBridge1 : q11EdgeS004G029082P02LogArgument = N3.frac (423757296051513100769295484261901455905241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (50539963560139607602310648746218627088361 : Int) * 423757296051513100769295484261901455905241 + (-141324895077771466489930416451090918543414 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082P02LogArgument.num = (423757296051513100769295484261901455905241 : Int) ∧ q11EdgeS004G029082P02LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (50539963560139607602310648746218627088361) (-141324895077771466489930416451090918543414) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 423757296051513100769295484261901455905241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (423757296051513100769295484261901455905241 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 423757296051513100769295484261901455905241 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (606168595816076384181758136477624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (423757296051513100769295484261901455905241 : Int) * 1 * (606168595816076384181758136477624100000000 : Int) = (423757296051513100769295484261901455905241 : Int) * 151542148954019096045439534119406025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082P02LogArgument / pow2z (2 : Int)) = N3.frac (423757296051513100769295484261901455905241) (606168595816076384181758136477624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (606168595816076384181758136477624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606168595816076384181758136477624099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (423757296051513100769295484261901455905241 : Int) * 3 ≤ (4 : Int) * 606168595816076384181758136477624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1153402495109766234419146093124792032284277 rfl
  have hBridge42 : (q11EdgeS004G029082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (606168595816076384181758136477624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606168595816076384181758136477624099999999 rfl
  have hInt45 : (2 : Int) * 606168595816076384181758136477624100000000 ≤ (423757296051513100769295484261901455905241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58934696522386533944370179830456167715723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G029082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 423757296051513100769295484261901455905241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G029082P02LogDown_exact : rdn (q11EdgeS004G029082P02LogArgument / pow2z q11EdgeS004G029082P02LogK) = q11EdgeS004G029082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P02LogArgument = N3.frac (423757296051513100769295484261901455905241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606168595816076384181758136477624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (423757296051513100769295484261901455905241 : Int) * 1 * (606168595816076384181758136477624100000000 : Int) = (423757296051513100769295484261901455905241 : Int) * 151542148954019096045439534119406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P02LogArgument / pow2z q11EdgeS004G029082P02LogK) = N3.frac (423757296051513100769295484261901455905241) (606168595816076384181758136477624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606168595816076384181758136477624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (768641063854 : Int) * 606168595816076384181758136477624100000000 ≤ (423757296051513100769295484261901455905241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 601221721045004419247947192966538119574016 rfl
  have hInt18 : (423757296051513100769295484261901455905241 : Int) * 1099511627776 < ((768641063854 : Int)+1) * 606168595816076384181758136477624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4946874771071964933810943511085980425983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082P02LogArgument / pow2z q11EdgeS004G029082P02LogK)) = N3.frac (768641063854) 1099511627776 := root129_rdn_cert (768641063854 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P02LogDown = N3.frac (384320531927) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (768641063854 : Int) * 549755813888 = (384320531927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082P02LogArgument / pow2z q11EdgeS004G029082P02LogK)) = q11EdgeS004G029082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P02LogUp_exact : rup (q11EdgeS004G029082P02LogArgument / pow2z q11EdgeS004G029082P02LogK) = q11EdgeS004G029082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P02LogArgument = N3.frac (423757296051513100769295484261901455905241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606168595816076384181758136477624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (423757296051513100769295484261901455905241 : Int) * 1 * (606168595816076384181758136477624100000000 : Int) = (423757296051513100769295484261901455905241 : Int) * 151542148954019096045439534119406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P02LogArgument / pow2z q11EdgeS004G029082P02LogK) = N3.frac (423757296051513100769295484261901455905241) (606168595816076384181758136477624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606168595816076384181758136477624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((768641063855 : Int)-1) * 606168595816076384181758136477624100000000 < (423757296051513100769295484261901455905241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601221721045004419247947192966538119574015 rfl
  have hInt18 : (423757296051513100769295484261901455905241 : Int) * 1099511627776 ≤ (768641063855 : Int) * 606168595816076384181758136477624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4946874771071964933810943511085980425984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082P02LogArgument / pow2z q11EdgeS004G029082P02LogK)) = N3.frac (768641063855) 1099511627776 := root129_rup_cert (768641063855 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P02LogUp = N3.frac (768641063855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (768641063855 : Int) * 1099511627776 = (768641063855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082P02LogArgument / pow2z q11EdgeS004G029082P02LogK)) = q11EdgeS004G029082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P02LogY_exact : logCoordinate q11EdgeS004G029082P02LogDown = q11EdgeS004G029082P02LogY := by
  have hBridge1 : q11EdgeS004G029082P02LogDown = N3.frac (384320531927) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((384320531927 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-165435281961 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082P02LogDown - (1 : Rat)) = N3.frac (-165435281961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((384320531927 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (934076345815 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082P02LogDown + (1 : Rat)) = N3.frac (934076345815) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-165435281961 : Int) * 549755813888 * (934076345815 : Int) = (-165435281961 : Int) * 549755813888 * (934076345815 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082P02LogDown - (1 : Rat)) / (q11EdgeS004G029082P02LogDown + (1 : Rat))) = N3.frac (-165435281961) (934076345815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082P02LogDown = ((q11EdgeS004G029082P02LogDown - (1 : Rat)) / (q11EdgeS004G029082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082P02LogDown = N3.frac (-165435281961) (934076345815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt23 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-165435281961 : Int) * 934076345815 = (-165435281961 : Int) * 934076345815 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082P02LogDown = q11EdgeS004G029082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082P02LogH0 : Rat := ((39347617439161179573093936655008474943945577217745035167680172541385961409506414676772651465497806021913231241828425719132 : Rat) / 38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125)
def q11EdgeS004G029082P02LogH1 : Rat := ((45481190936274750534216677318129936243885582381810612611141673770783238838016211383680833866067501 : Rat) / 133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375)
def q11EdgeS004G029082P02LogH2 : Rat := ((10463486948352862367705736285066491483964444927143596195571357135999318752 : Rat) / 51142855309524065193026971560003958975616098282677457897155888632198328125)
def q11EdgeS004G029082P02LogH3 : Rat := ((8583336037359550820824654194278264476369952036887 : Rat) / 58616545801065596426769826026214474660189780998125)
def q11EdgeS004G029082P02LogH4 : Rat := ((9843804310579778296206164 : Rat) / 86377363361299243333408275)
def q11EdgeS004G029082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P02LogP1 : Rat := ((27368832517515572005521 : Rat) / 872498619811103468014225)
def q11EdgeS004G029082P02LogP2 : Rat := ((749052993371817763028381911145590946054481441 : Rat) / 761253841572280473074932805535252917664802350625)
def q11EdgeS004G029082P02LogP3 : Rat := ((20500705922336982218203595647781928993929535662687825715666044035761 : Rat) / 664192926097715132376973656623428038644364912762044907755271280937640625)
def q11EdgeS004G029082P02LogP4 : Rat := ((561080386879280465632196877884759880216064047518343976603117876392266427072234599413436481 : Rat) / 579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625)
def q11EdgeS004G029082P02LogP5 : Rat := ((15356115137361868701679220077785724847874599073239201652626516986042647821175110794179118568661444173743714811601 : Rat) / 505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625)
def q11EdgeS004G029082P02LogP6 : Rat := ((420278943314142616796783856011738251530840321234730516388028499701858445776635553757207507447464133679882011273245205445802800246849121 : Rat) / 441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625)
theorem q11EdgeS004G029082P02LogH6_exact : hsum (q11EdgeS004G029082P02LogY ^ 2) 6 0 = q11EdgeS004G029082P02LogH6 := by
  have hBridge1 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt2 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge6 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge8 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082P02LogH5_exact : hsum (q11EdgeS004G029082P02LogY ^ 2) 5 1 = q11EdgeS004G029082P02LogH5 := by
  have hBridge1 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt2 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge6 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge8 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27368832517515572005521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 872498619811103468014225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH6)) = q11EdgeS004G029082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 5 0 q11EdgeS004G029082P02LogH6 q11EdgeS004G029082P02LogH5 q11EdgeS004G029082P02LogH6_exact hBridge32
theorem q11EdgeS004G029082P02LogH4_exact : hsum (q11EdgeS004G029082P02LogY ^ 2) 4 2 = q11EdgeS004G029082P02LogH4 := by
  have hBridge1 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt2 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge6 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge8 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P02LogH4 = N3.frac (9843804310579778296206164) (86377363361299243333408275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9597484817922138148156475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27368832517515572005521 : Int) * (1 : Int) * (9597484817922138148156475 : Int) = (27368832517515572005521 : Int) * 872498619811103468014225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH5) = N3.frac (27368832517515572005521) (9597484817922138148156475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9597484817922138148156475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86377363361299243333408275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9597484817922138148156475 + (27368832517515572005521 : Int) * 9) * (86377363361299243333408275 : Int) = (9843804310579778296206164 : Int) * 9 * 9597484817922138148156475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH5)) = N3.frac (9843804310579778296206164) (86377363361299243333408275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86377363361299243333408275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86377363361299243333408275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9843804310579778296206164 : Int) * 86377363361299243333408275 = (9843804310579778296206164 : Int) * 86377363361299243333408275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH5)) = q11EdgeS004G029082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 4 1 q11EdgeS004G029082P02LogH5 q11EdgeS004G029082P02LogH4 q11EdgeS004G029082P02LogH5_exact hBridge32
theorem q11EdgeS004G029082P02LogH3_exact : hsum (q11EdgeS004G029082P02LogY ^ 2) 3 3 = q11EdgeS004G029082P02LogH3 := by
  have hBridge1 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt2 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge6 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge8 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P02LogH3 = N3.frac (8583336037359550820824654194278264476369952036887) (58616545801065596426769826026214474660189780998125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P02LogH4 = N3.frac (9843804310579778296206164) (86377363361299243333408275) := rfl
  have hInt19 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86377363361299243333408275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8373792257295085203824260860887782094312825856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27368832517515572005521 : Int) * (9843804310579778296206164 : Int) * (8373792257295085203824260860887782094312825856875 : Int) = (29934825723495088142913333341497483151018025716 : Int) * 872498619811103468014225 * 86377363361299243333408275 := rfl
  have hBridge23 : ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH4) = N3.frac (29934825723495088142913333341497483151018025716) (8373792257295085203824260860887782094312825856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8373792257295085203824260860887782094312825856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58616545801065596426769826026214474660189780998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8373792257295085203824260860887782094312825856875 + (29934825723495088142913333341497483151018025716 : Int) * 7) * (58616545801065596426769826026214474660189780998125 : Int) = (8583336037359550820824654194278264476369952036887 : Int) * 7 * 8373792257295085203824260860887782094312825856875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH4)) = N3.frac (8583336037359550820824654194278264476369952036887) (58616545801065596426769826026214474660189780998125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58616545801065596426769826026214474660189780998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58616545801065596426769826026214474660189780998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8583336037359550820824654194278264476369952036887 : Int) * 58616545801065596426769826026214474660189780998125 = (8583336037359550820824654194278264476369952036887 : Int) * 58616545801065596426769826026214474660189780998125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH4)) = q11EdgeS004G029082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 3 2 q11EdgeS004G029082P02LogH4 q11EdgeS004G029082P02LogH3 q11EdgeS004G029082P02LogH4_exact hBridge32
theorem q11EdgeS004G029082P02LogH2_exact : hsum (q11EdgeS004G029082P02LogY ^ 2) 2 4 = q11EdgeS004G029082P02LogH2 := by
  have hBridge1 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt2 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge6 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge8 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P02LogH2 = N3.frac (10463486948352862367705736285066491483964444927143596195571357135999318752) (51142855309524065193026971560003958975616098282677457897155888632198328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P02LogH3 = N3.frac (8583336037359550820824654194278264476369952036887) (58616545801065596426769826026214474660189780998125) := rfl
  have hInt19 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58616545801065596426769826026214474660189780998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51142855309524065193026971560003958975616098282677457897155888632198328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27368832517515572005521 : Int) * (8583336037359550820824654194278264476369952036887 : Int) * (51142855309524065193026971560003958975616098282677457897155888632198328125 : Int) = (234915886448049329100341973065699688841225270608104616140179409559653127 : Int) * 872498619811103468014225 * 58616545801065596426769826026214474660189780998125 := rfl
  have hBridge23 : ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH3) = N3.frac (234915886448049329100341973065699688841225270608104616140179409559653127) (51142855309524065193026971560003958975616098282677457897155888632198328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51142855309524065193026971560003958975616098282677457897155888632198328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51142855309524065193026971560003958975616098282677457897155888632198328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51142855309524065193026971560003958975616098282677457897155888632198328125 + (234915886448049329100341973065699688841225270608104616140179409559653127 : Int) * 5) * (51142855309524065193026971560003958975616098282677457897155888632198328125 : Int) = (10463486948352862367705736285066491483964444927143596195571357135999318752 : Int) * 5 * 51142855309524065193026971560003958975616098282677457897155888632198328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH3)) = N3.frac (10463486948352862367705736285066491483964444927143596195571357135999318752) (51142855309524065193026971560003958975616098282677457897155888632198328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51142855309524065193026971560003958975616098282677457897155888632198328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51142855309524065193026971560003958975616098282677457897155888632198328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10463486948352862367705736285066491483964444927143596195571357135999318752 : Int) * 51142855309524065193026971560003958975616098282677457897155888632198328125 = (10463486948352862367705736285066491483964444927143596195571357135999318752 : Int) * 51142855309524065193026971560003958975616098282677457897155888632198328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH3)) = q11EdgeS004G029082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 2 3 q11EdgeS004G029082P02LogH3 q11EdgeS004G029082P02LogH2 q11EdgeS004G029082P02LogH3_exact hBridge32
theorem q11EdgeS004G029082P02LogH1_exact : hsum (q11EdgeS004G029082P02LogY ^ 2) 1 5 = q11EdgeS004G029082P02LogH1 := by
  have hBridge1 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt2 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge6 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge8 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P02LogH1 = N3.frac (45481190936274750534216677318129936243885582381810612611141673770783238838016211383680833866067501) (133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P02LogH2 = N3.frac (10463486948352862367705736285066491483964444927143596195571357135999318752) (51142855309524065193026971560003958975616098282677457897155888632198328125) := rfl
  have hInt19 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51142855309524065193026971560003958975616098282677457897155888632198328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44622070670758711733886690940155975717985090315097354707835826283189055667956242296782458717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27368832517515572005521 : Int) * (10463486948352862367705736285066491483964444927143596195571357135999318752 : Int) * (44622070670758711733886690940155975717985090315097354707835826283189055667956242296782458717578125 : Int) = (286373421838679600109995459324653508633497355571085967768615829198061056686656362299458382829792 : Int) * 872498619811103468014225 * 51142855309524065193026971560003958975616098282677457897155888632198328125 := rfl
  have hBridge23 : ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH2) = N3.frac (286373421838679600109995459324653508633497355571085967768615829198061056686656362299458382829792) (44622070670758711733886690940155975717985090315097354707835826283189055667956242296782458717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44622070670758711733886690940155975717985090315097354707835826283189055667956242296782458717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44622070670758711733886690940155975717985090315097354707835826283189055667956242296782458717578125 + (286373421838679600109995459324653508633497355571085967768615829198061056686656362299458382829792 : Int) * 3) * (133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375 : Int) = (45481190936274750534216677318129936243885582381810612611141673770783238838016211383680833866067501 : Int) * 3 * 44622070670758711733886690940155975717985090315097354707835826283189055667956242296782458717578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH2)) = N3.frac (45481190936274750534216677318129936243885582381810612611141673770783238838016211383680833866067501) (133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45481190936274750534216677318129936243885582381810612611141673770783238838016211383680833866067501 : Int) * 133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375 = (45481190936274750534216677318129936243885582381810612611141673770783238838016211383680833866067501 : Int) * 133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH2)) = q11EdgeS004G029082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 1 4 q11EdgeS004G029082P02LogH2 q11EdgeS004G029082P02LogH1 q11EdgeS004G029082P02LogH2_exact hBridge32
theorem q11EdgeS004G029082P02LogH0_exact : hsum (q11EdgeS004G029082P02LogY ^ 2) 0 6 = q11EdgeS004G029082P02LogH0 := by
  have hBridge1 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt2 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge6 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge8 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P02LogH0 = N3.frac (39347617439161179573093936655008474943945577217745035167680172541385961409506414676772651465497806021913231241828425719132) (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P02LogH1 = N3.frac (45481190936274750534216677318129936243885582381810612611141673770783238838016211383680833866067501) (133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375) := rfl
  have hInt19 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27368832517515572005521 : Int) * (45481190936274750534216677318129936243885582381810612611141673770783238838016211383680833866067501 : Int) * (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 : Int) = (414922365810683632030477073383243670386821910827102853083250559695582079641312939597839174941165880737676018133376891007 : Int) * 872498619811103468014225 * 133866212012276135201660072820467927153955270945292064123507478849567167003868726890347376152734375 := rfl
  have hBridge23 : ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH1) = N3.frac (414922365810683632030477073383243670386821910827102853083250559695582079641312939597839174941165880737676018133376891007) (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 + (414922365810683632030477073383243670386821910827102853083250559695582079641312939597839174941165880737676018133376891007 : Int) * 1) * (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 : Int) = (39347617439161179573093936655008474943945577217745035167680172541385961409506414676772651465497806021913231241828425719132 : Int) * 1 * 38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH1)) = N3.frac (39347617439161179573093936655008474943945577217745035167680172541385961409506414676772651465497806021913231241828425719132) (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39347617439161179573093936655008474943945577217745035167680172541385961409506414676772651465497806021913231241828425719132 : Int) * 38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 = (39347617439161179573093936655008474943945577217745035167680172541385961409506414676772651465497806021913231241828425719132 : Int) * 38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P02LogY ^ 2) * q11EdgeS004G029082P02LogH1)) = q11EdgeS004G029082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 0 5 q11EdgeS004G029082P02LogH1 q11EdgeS004G029082P02LogH0 q11EdgeS004G029082P02LogH1_exact hBridge32
theorem q11EdgeS004G029082P02LogP0_exact : (q11EdgeS004G029082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P02LogP0 := by
  have hBridge1 : q11EdgeS004G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082P02LogP1_exact : (q11EdgeS004G029082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P02LogP1 := by
  have hBridge1 : q11EdgeS004G029082P02LogP1 = N3.frac (27368832517515572005521) (872498619811103468014225) := rfl
  have hBridge2 : q11EdgeS004G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt4 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge8 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge10 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27368832517515572005521 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 1 * 872498619811103468014225 := rfl
  have hBridge15 : (q11EdgeS004G029082P02LogP0 * (q11EdgeS004G029082P02LogY ^ 2)) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27368832517515572005521 : Int) * 872498619811103468014225 = (27368832517515572005521 : Int) * 872498619811103468014225 := rfl
  have hBridge19 : (q11EdgeS004G029082P02LogP0 * (q11EdgeS004G029082P02LogY ^ 2)) = q11EdgeS004G029082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 0 q11EdgeS004G029082P02LogP0 q11EdgeS004G029082P02LogP1 q11EdgeS004G029082P02LogP0_exact hBridge19
theorem q11EdgeS004G029082P02LogP2_exact : (q11EdgeS004G029082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P02LogP2 := by
  have hBridge1 : q11EdgeS004G029082P02LogP2 = N3.frac (749052993371817763028381911145590946054481441) (761253841572280473074932805535252917664802350625) := rfl
  have hBridge2 : q11EdgeS004G029082P02LogP1 = N3.frac (27368832517515572005521) (872498619811103468014225) := rfl
  have hBridge3 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt4 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge8 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge10 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge9.trans hBridge8
  have hInt11 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (761253841572280473074932805535252917664802350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27368832517515572005521 : Int) * (27368832517515572005521 : Int) * (761253841572280473074932805535252917664802350625 : Int) = (749052993371817763028381911145590946054481441 : Int) * 872498619811103468014225 * 872498619811103468014225 := rfl
  have hBridge15 : (q11EdgeS004G029082P02LogP1 * (q11EdgeS004G029082P02LogY ^ 2)) = N3.frac (749052993371817763028381911145590946054481441) (761253841572280473074932805535252917664802350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (761253841572280473074932805535252917664802350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (761253841572280473074932805535252917664802350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (749052993371817763028381911145590946054481441 : Int) * 761253841572280473074932805535252917664802350625 = (749052993371817763028381911145590946054481441 : Int) * 761253841572280473074932805535252917664802350625 := rfl
  have hBridge19 : (q11EdgeS004G029082P02LogP1 * (q11EdgeS004G029082P02LogY ^ 2)) = q11EdgeS004G029082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 1 q11EdgeS004G029082P02LogP1 q11EdgeS004G029082P02LogP2 q11EdgeS004G029082P02LogP1_exact hBridge19
theorem q11EdgeS004G029082P02LogP3_exact : (q11EdgeS004G029082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P02LogP3 := by
  have hBridge1 : q11EdgeS004G029082P02LogP3 = N3.frac (20500705922336982218203595647781928993929535662687825715666044035761) (664192926097715132376973656623428038644364912762044907755271280937640625) := rfl
  have hBridge2 : q11EdgeS004G029082P02LogP2 = N3.frac (749052993371817763028381911145590946054481441) (761253841572280473074932805535252917664802350625) := rfl
  have hBridge3 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt4 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge8 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge10 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge9.trans hBridge8
  have hInt11 : (761253841572280473074932805535252917664802350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (664192926097715132376973656623428038644364912762044907755271280937640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (749052993371817763028381911145590946054481441 : Int) * (27368832517515572005521 : Int) * (664192926097715132376973656623428038644364912762044907755271280937640625 : Int) = (20500705922336982218203595647781928993929535662687825715666044035761 : Int) * 761253841572280473074932805535252917664802350625 * 872498619811103468014225 := rfl
  have hBridge15 : (q11EdgeS004G029082P02LogP2 * (q11EdgeS004G029082P02LogY ^ 2)) = N3.frac (20500705922336982218203595647781928993929535662687825715666044035761) (664192926097715132376973656623428038644364912762044907755271280937640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (664192926097715132376973656623428038644364912762044907755271280937640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (664192926097715132376973656623428038644364912762044907755271280937640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20500705922336982218203595647781928993929535662687825715666044035761 : Int) * 664192926097715132376973656623428038644364912762044907755271280937640625 = (20500705922336982218203595647781928993929535662687825715666044035761 : Int) * 664192926097715132376973656623428038644364912762044907755271280937640625 := rfl
  have hBridge19 : (q11EdgeS004G029082P02LogP2 * (q11EdgeS004G029082P02LogY ^ 2)) = q11EdgeS004G029082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 2 q11EdgeS004G029082P02LogP2 q11EdgeS004G029082P02LogP3 q11EdgeS004G029082P02LogP2_exact hBridge19
theorem q11EdgeS004G029082P02LogP4_exact : (q11EdgeS004G029082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P02LogP4 := by
  have hBridge1 : q11EdgeS004G029082P02LogP4 = N3.frac (561080386879280465632196877884759880216064047518343976603117876392266427072234599413436481) (579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625) := rfl
  have hBridge2 : q11EdgeS004G029082P02LogP3 = N3.frac (20500705922336982218203595647781928993929535662687825715666044035761) (664192926097715132376973656623428038644364912762044907755271280937640625) := rfl
  have hBridge3 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt4 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge8 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge10 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge9.trans hBridge8
  have hInt11 : (664192926097715132376973656623428038644364912762044907755271280937640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20500705922336982218203595647781928993929535662687825715666044035761 : Int) * (27368832517515572005521 : Int) * (579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625 : Int) = (561080386879280465632196877884759880216064047518343976603117876392266427072234599413436481 : Int) * 664192926097715132376973656623428038644364912762044907755271280937640625 * 872498619811103468014225 := rfl
  have hBridge15 : (q11EdgeS004G029082P02LogP3 * (q11EdgeS004G029082P02LogY ^ 2)) = N3.frac (561080386879280465632196877884759880216064047518343976603117876392266427072234599413436481) (579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (561080386879280465632196877884759880216064047518343976603117876392266427072234599413436481 : Int) * 579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625 = (561080386879280465632196877884759880216064047518343976603117876392266427072234599413436481 : Int) * 579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625 := rfl
  have hBridge19 : (q11EdgeS004G029082P02LogP3 * (q11EdgeS004G029082P02LogY ^ 2)) = q11EdgeS004G029082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 3 q11EdgeS004G029082P02LogP3 q11EdgeS004G029082P02LogP4 q11EdgeS004G029082P02LogP3_exact hBridge19
theorem q11EdgeS004G029082P02LogP5_exact : (q11EdgeS004G029082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P02LogP5 := by
  have hBridge1 : q11EdgeS004G029082P02LogP5 = N3.frac (15356115137361868701679220077785724847874599073239201652626516986042647821175110794179118568661444173743714811601) (505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625) := rfl
  have hBridge2 : q11EdgeS004G029082P02LogP4 = N3.frac (561080386879280465632196877884759880216064047518343976603117876392266427072234599413436481) (579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625) := rfl
  have hBridge3 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt4 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge8 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge10 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge9.trans hBridge8
  have hInt11 : (579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (561080386879280465632196877884759880216064047518343976603117876392266427072234599413436481 : Int) * (27368832517515572005521 : Int) * (505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625 : Int) = (15356115137361868701679220077785724847874599073239201652626516986042647821175110794179118568661444173743714811601 : Int) * 579507411308554697842684297924103580753053120975290320880984756924533190492938211646525437890625 * 872498619811103468014225 := rfl
  have hBridge15 : (q11EdgeS004G029082P02LogP4 * (q11EdgeS004G029082P02LogY ^ 2)) = N3.frac (15356115137361868701679220077785724847874599073239201652626516986042647821175110794179118568661444173743714811601) (505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15356115137361868701679220077785724847874599073239201652626516986042647821175110794179118568661444173743714811601 : Int) * 505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625 = (15356115137361868701679220077785724847874599073239201652626516986042647821175110794179118568661444173743714811601 : Int) * 505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625 := rfl
  have hBridge19 : (q11EdgeS004G029082P02LogP4 * (q11EdgeS004G029082P02LogY ^ 2)) = q11EdgeS004G029082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 4 q11EdgeS004G029082P02LogP4 q11EdgeS004G029082P02LogP5 q11EdgeS004G029082P02LogP4_exact hBridge19
theorem q11EdgeS004G029082P02LogP6_exact : (q11EdgeS004G029082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P02LogP6 := by
  have hBridge1 : q11EdgeS004G029082P02LogP6 = N3.frac (420278943314142616796783856011738251530840321234730516388028499701858445776635553757207507447464133679882011273245205445802800246849121) (441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625) := rfl
  have hBridge2 : q11EdgeS004G029082P02LogP5 = N3.frac (15356115137361868701679220077785724847874599073239201652626516986042647821175110794179118568661444173743714811601) (505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625) := rfl
  have hBridge3 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hInt4 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge8 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge10 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge9.trans hBridge8
  have hInt11 : (505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15356115137361868701679220077785724847874599073239201652626516986042647821175110794179118568661444173743714811601 : Int) * (27368832517515572005521 : Int) * (441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625 : Int) = (420278943314142616796783856011738251530840321234730516388028499701858445776635553757207507447464133679882011273245205445802800246849121 : Int) * 505619416537019427806018955605522484072191627362570549540219765995978952335910412171101458318917404430851366541494140625 * 872498619811103468014225 := rfl
  have hBridge15 : (q11EdgeS004G029082P02LogP5 * (q11EdgeS004G029082P02LogY ^ 2)) = N3.frac (420278943314142616796783856011738251530840321234730516388028499701858445776635553757207507447464133679882011273245205445802800246849121) (441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (420278943314142616796783856011738251530840321234730516388028499701858445776635553757207507447464133679882011273245205445802800246849121 : Int) * 441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625 = (420278943314142616796783856011738251530840321234730516388028499701858445776635553757207507447464133679882011273245205445802800246849121 : Int) * 441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625 := rfl
  have hBridge19 : (q11EdgeS004G029082P02LogP5 * (q11EdgeS004G029082P02LogY ^ 2)) = q11EdgeS004G029082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02LogY ^ 2) 5 q11EdgeS004G029082P02LogP5 q11EdgeS004G029082P02LogP6 q11EdgeS004G029082P02LogP5_exact hBridge19
def q11EdgeS004G029082P02LogPositive : QI := ⟨((565312297513 : Rat) / 549755813888), ((565312297897 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082P02LogPositive_exact : logPos q11EdgeS004G029082P02LogArgument q11EdgeS004G029082P02LogK = q11EdgeS004G029082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082P02LogArgument q11EdgeS004G029082P02LogK q11EdgeS004G029082P02LogDown q11EdgeS004G029082P02LogUp q11EdgeS004G029082P02LogY q11EdgeS004G029082P02LogH0 q11EdgeS004G029082P02LogP6 q11EdgeS004G029082P02LogPositive
    q11EdgeS004G029082P02LogDown_exact q11EdgeS004G029082P02LogUp_exact q11EdgeS004G029082P02LogY_exact q11EdgeS004G029082P02LogH0_exact q11EdgeS004G029082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P02LogDown = N3.frac (384320531927) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082P02LogUp = N3.frac (768641063855) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P02LogY = N3.frac (-165435281961) (934076345815) := rfl
  have hBridge7 : q11EdgeS004G029082P02LogH0 = N3.frac (39347617439161179573093936655008474943945577217745035167680172541385961409506414676772651465497806021913231241828425719132) (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125) := rfl
  have hBridge8 : q11EdgeS004G029082P02LogP6 = N3.frac (420278943314142616796783856011738251530840321234730516388028499701858445776635553757207507447464133679882011273245205445802800246849121) (441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (384320531927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384320531926 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (934076345815 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 934076345814 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-165435281961 : Int) * 1 < (0 : Int) * 934076345815 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165435281960 rfl
  have hBridge16 : q11EdgeS004G029082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082P02LogY) = N3.frac (165435281961) (934076345815) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-165435281961) (934076345815))
  have hInt18 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-165435281961 : Int) * (39347617439161179573093936655008474943945577217745035167680172541385961409506414676772651465497806021913231241828425719132 : Int) * (36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 : Int) = (-6509484185541190506000149019660800235196240236856547785573030258653316467508758697890072272688209402462099155168479786029346612177852 : Int) * 934076345815 * 38932695073350495941063459581625231273558755306917932314596921981690379329865101737174812290556640141175555223695048828125 := rfl
  have hBridge22 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0) = N3.frac (-6509484185541190506000149019660800235196240236856547785573030258653316467508758697890072272688209402462099155168479786029346612177852) (36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6509484185541190506000149019660800235196240236856547785573030258653316467508758697890072272688209402462099155168479786029346612177852 : Int) * (36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 : Int) = (-13018968371082381012000298039321600470392480473713095571146060517306632935017517395780144545376418804924198310336959572058693224355704 : Int) * 1 * 36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) = N3.frac (-13018968371082381012000298039321600470392480473713095571146060517306632935017517395780144545376418804924198310336959572058693224355704) (36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (412069875162617600323769862921509305201488838213261101569633839630563738329977272261777332218132531938809435531654564343750723321173122173396145267333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165435281961 : Int) * (420278943314142616796783856011738251530840321234730516388028499701858445776635553757207507447464133679882011273245205445802800246849121 : Int) * (412069875162617600323769862921509305201488838213261101569633839630563738329977272261777332218132531938809435531654564343750723321173122173396145267333984375 : Int) = (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281 : Int) * 934076345815 * 441152243078244875385427183130717383652354637603623365414184422813965419214845287192963250938409624776447573285725153564278220926669941650390625 := rfl
  have hBridge32 : ((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) = N3.frac (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281) (412069875162617600323769862921509305201488838213261101569633839630563738329977272261777332218132531938809435531654564343750723321173122173396145267333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (934076345815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-165435281961 : Int) * (-165435281961 : Int) * (872498619811103468014225 : Int) = (27368832517515572005521 : Int) * 934076345815 * 934076345815 := rfl
  have hBridge37 : (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) = N3.frac (27368832517515572005521) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082P02LogY ^ 2) = (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogY) := pow_two q11EdgeS004G029082P02LogY
  have hBridge39 : (q11EdgeS004G029082P02LogY ^ 2) = N3.frac (27368832517515572005521) (872498619811103468014225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 872498619811103468014225 - (27368832517515572005521 : Int) * 1) * (872498619811103468014225 : Int) = (845129787293587896008704 : Int) * 1 * 872498619811103468014225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2)) = N3.frac (845129787293587896008704) (872498619811103468014225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (412069875162617600323769862921509305201488838213261101569633839630563738329977272261777332218132531938809435531654564343750723321173122173396145267333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (872498619811103468014225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (399143927610653681343902497979365315050385729444243011368471336633914979435924763326793521245217698687436405701726392926404519721102799376325017600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (845129787293587896008704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281 : Int) * 872498619811103468014225 * (399143927610653681343902497979365315050385729444243011368471336633914979435924763326793521245217698687436405701726392926404519721102799376325017600000000000 : Int) = (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281 : Int) * 412069875162617600323769862921509305201488838213261101569633839630563738329977272261777332218132531938809435531654564343750723321173122173396145267333984375 * (845129787293587896008704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))) = N3.frac (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281) (399143927610653681343902497979365315050385729444243011368471336633914979435924763326793521245217698687436405701726392926404519721102799376325017600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (399143927610653681343902497979365315050385729444243011368471336633914979435924763326793521245217698687436405701726392926404519721102799376325017600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (199571963805326840671951248989682657525192864722121505684235668316957489717962381663396760622608849343718202850863196463202259860551399688162508800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281 : Int) * (199571963805326840671951248989682657525192864722121505684235668316957489717962381663396760622608849343718202850863196463202259860551399688162508800000000000 : Int) = (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281 : Int) * 1 * 399143927610653681343902497979365315050385729444243011368471336633914979435924763326793521245217698687436405701726392926404519721102799376325017600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2)))) = N3.frac (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281) (199571963805326840671951248989682657525192864722121505684235668316957489717962381663396760622608849343718202850863196463202259860551399688162508800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G029082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G029082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G029082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((768641063855 : Int) * 549755813888 - (384320531927 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G029082P02LogUp - q11EdgeS004G029082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (768641063854 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (384320531927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (768641063854 : Int) = (1 : Int) * 1099511627776 * (384320531927 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082P02LogUp - q11EdgeS004G029082P02LogDown) / q11EdgeS004G029082P02LogDown) = N3.frac (1) (768641063854) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (199571963805326840671951248989682657525192864722121505684235668316957489717962381663396760622608849343718202850863196463202259860551399688162508800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3073408242602033346348049234441112925887970116720671187537229292081145341656620677616310113588176279893260323903293225533314801852491555197702635520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13018968371082381012000298039321600470392480473713095571146060517306632935017517395780144545376418804924198310336959572058693224355704 : Int) * 199571963805326840671951248989682657525192864722121505684235668316957489717962381663396760622608849343718202850863196463202259860551399688162508800000000000 - (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281 : Int) * 36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875) * (3073408242602033346348049234441112925887970116720671187537229292081145341656620677616310113588176279893260323903293225533314801852491555197702635520000000000 : Int) = (-1100271798094226184176933013034011715312801172817119250447938128855706593036895706650931044601126257380000637010026577748118737156535924239578404789041701489 : Int) * 36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 * 199571963805326840671951248989682657525192864722121505684235668316957489717962381663396760622608849343718202850863196463202259860551399688162508800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))))) = N3.frac (-1100271798094226184176933013034011715312801172817119250447938128855706593036895706650931044601126257380000637010026577748118737156535924239578404789041701489) (3073408242602033346348049234441112925887970116720671187537229292081145341656620677616310113588176279893260323903293225533314801852491555197702635520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3073408242602033346348049234441112925887970116720671187537229292081145341656620677616310113588176279893260323903293225533314801852491555197702635520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1100271798094226184176933013034011715312801172817119250447938128855706593036895706650931044601126257380000637010026577748118737156535924239578404789041701489 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3073408242602033346348049234441112925887970116720671187537229292081145341656620677616310113588176279893260323903293225533314801852491555197702635520000000000) * (150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 : Int) = (154315269435760030621796961147580156107214242800080280528312343540726525232639462294886093714162686876939605387891860441252045774861060244557827203348839815361599091 : Int) * 3073408242602033346348049234441112925887970116720671187537229292081145341656620677616310113588176279893260323903293225533314801852491555197702635520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))))) + ((q11EdgeS004G029082P02LogK : Rat) * L2.lo)) = N3.frac (154315269435760030621796961147580156107214242800080280528312343540726525232639462294886093714162686876939605387891860441252045774861060244557827203348839815361599091) (150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (199571963805326840671951248989682657525192864722121505684235668316957489717962381663396760622608849343718202850863196463202259860551399688162508800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13018968371082381012000298039321600470392480473713095571146060517306632935017517395780144545376418804924198310336959572058693224355704 : Int) * 199571963805326840671951248989682657525192864722121505684235668316957489717962381663396760622608849343718202850863196463202259860551399688162508800000000000 + (69528965489446319608742311857274742567733708430735458644504626133080756412766932461760996930557236349765877048201101178417758962840844734460006281 : Int) * 36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875) * (15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000 : Int) = (-5501358979763670235509931845423742550543695508654605153906430013024820540690042045688547623894437759594188787186187823317624104306344740920401934838367540171 : Int) * 36366109546844884637346545931026444746810020787785641006514197869303997861181602727553457206221696455353208341752806111282997998046875 * 199571963805326840671951248989682657525192864722121505684235668316957489717962381663396760622608849343718202850863196463202259860551399688162508800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))))) = N3.frac (-5501358979763670235509931845423742550543695508654605153906430013024820540690042045688547623894437759594188787186187823317624104306344740920401934838367540171) (15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (768641063854 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5501358979763670235509931845423742550543695508654605153906430013024820540690042045688547623894437759594188787186187823317624104306344740920401934838367540171 : Int) * 768641063854 + (1 : Int) * 15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000) * (15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000 : Int) = (-5501358979743677755358065969007448632464678490811571548836526719024004540330575350892281520645579328004754199794011035611191759530128496056089000438367540171 : Int) * 15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000 * 768641063854 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))))) + ((q11EdgeS004G029082P02LogUp - q11EdgeS004G029082P02LogDown) / q11EdgeS004G029082P02LogDown)) = N3.frac (-5501358979743677755358065969007448632464678490811571548836526719024004540330575350892281520645579328004754199794011035611191759530128496056089000438367540171) (15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5501358979743677755358065969007448632464678490811571548836526719024004540330575350892281520645579328004754199794011035611191759530128496056089000438367540171 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000) * (150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 : Int) = (154315269540520315441692792969734748661538538362760317956652613330001282427261293108198448751043723651074489044063770753052187664427310805076735128401241014834030989 : Int) * 15367041213010166731740246172205564629439850583603355937686146460405726708283103388081550567940881399466301619516466127666574009262457775988513177600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))))) + ((q11EdgeS004G029082P02LogUp - q11EdgeS004G029082P02LogDown) / q11EdgeS004G029082P02LogDown)) + ((q11EdgeS004G029082P02LogK : Rat) * L2.hi)) = N3.frac (154315269540520315441692792969734748661538538362760317956652613330001282427261293108198448751043723651074489044063770753052187664427310805076735128401241014834030989) (150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1130624595026 : Int) * 150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 ≤ (154315269435760030621796961147580156107214242800080280528312343540726525232639462294886093714162686876939605387891860441252045774861060244557827203348839815361599091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40942845440080139699766420659585075226482554537134666176641662849988523680151573091861858833516728419113988301876305547943117363425102349953199749311106587731951616 rfl
  have hInt115 : (154315269435760030621796961147580156107214242800080280528312343540726525232639462294886093714162686876939605387891860441252045774861060244557827203348839815361599091 : Int) * 1099511627776 < ((1130624595026 : Int)+1) * 150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109125916405722269789884420865859891857890986318366856652324611177411151205425608432372033431530941497549113451214183980050769445778586868684624250688893412268048383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))))) + ((q11EdgeS004G029082P02LogK : Rat) * L2.lo))) = N3.frac (1130624595026) 1099511627776 := root129_rdn_cert (1130624595026 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1130624595794 : Int)-1) * 150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 < (154315269540520315441692792969734748661538538362760317956652613330001282427261293108198448751043723651074489044063770753052187664427310805076735128401241014834030989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123353798310681098672307169562451243418838508262481646375994273400254316732794800937567749137515885320470359496324547361384519093412323554974444678659575195017150463 rfl
  have hInt119 : (154315269540520315441692792969734748661538538362760317956652613330001282427261293108198448751043723651074489044063770753052187664427310805076735128401241014834030989 : Int) * 1099511627776 ≤ (1130624595794 : Int) * 150068761845802409489650841525444967084373540855501522828966274027399674885577181524233892265047669916663101753090489527993886809203689218637824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26714963535121310817343671962993723665535032593019876452972000627145358152782380586666143127531784596192742256765942166609367715791365663663379321340424804982849536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))))) + ((q11EdgeS004G029082P02LogUp - q11EdgeS004G029082P02LogDown) / q11EdgeS004G029082P02LogDown)) + ((q11EdgeS004G029082P02LogK : Rat) * L2.hi))) = N3.frac (1130624595794) 1099511627776 := root129_rup_cert (1130624595794 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082P02LogPositive.lo = N3.frac (565312297513) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G029082P02LogPositive.hi = N3.frac (565312297897) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1130624595026 : Int) * 549755813888 = (565312297513 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))))) + ((q11EdgeS004G029082P02LogK : Rat) * L2.lo))) = q11EdgeS004G029082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1130624595794 : Int) * 549755813888 = (565312297897 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082P02LogY * q11EdgeS004G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P02LogY) * q11EdgeS004G029082P02LogP6) / ((1 : Rat) - (q11EdgeS004G029082P02LogY ^ 2))))) + ((q11EdgeS004G029082P02LogUp - q11EdgeS004G029082P02LogDown) / q11EdgeS004G029082P02LogDown)) + ((q11EdgeS004G029082P02LogK : Rat) * L2.hi))) = q11EdgeS004G029082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082P02LogValue : QI := ⟨((565312297513 : Rat) / 549755813888), ((565312297897 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082P02LogValue_exact : logI q11EdgeS004G029082P02LogArgument = q11EdgeS004G029082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082P02LogArgument q11EdgeS004G029082P02LogK q11EdgeS004G029082P02LogPositive q11EdgeS004G029082P02LogValue q11EdgeS004G029082P02LogK_exact q11EdgeS004G029082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P02LogArgument = N3.frac (423757296051513100769295484261901455905241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (423757296051513100769295484261901455905241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423757296051513100769295484261901455905240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P02LogPositive.lo = N3.frac (565312297513) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G029082P02LogPositive.hi = N3.frac (565312297897) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G029082P02LogValue.lo = N3.frac (565312297513) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G029082P02LogValue.hi = N3.frac (565312297897) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (565312297513 : Int) * 549755813888 = (565312297513 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G029082P02LogPositive.lo = q11EdgeS004G029082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (565312297897 : Int) * 549755813888 = (565312297897 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G029082P02LogPositive.hi = q11EdgeS004G029082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082P02AtanMagnitude : Rat := ((545824946076874584421 : Rat) / 354728662912500000000)
def q11EdgeS004G029082P02AtanReduced : Rat := ((354728662912500000000 : Rat) / 545824946076874584421)
def q11EdgeS004G029082P02AtanRatio : Rat := ((-218560186580623753263 : Rat) / 3247485773044998337684)
def q11EdgeS004G029082P02AtanDown : Rat := ((-73998620259 : Rat) / 1099511627776)
def q11EdgeS004G029082P02AtanUp : Rat := ((-36999310129 : Rat) / 549755813888)
def q11EdgeS004G029082P02AtanIndex : Nat := 3
theorem q11EdgeS004G029082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082P02AtanArgument = q11EdgeS004G029082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082P02AtanArgument = N3.frac (545824946076874584421) (354728662912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (0 : Int) * 354728662912500000000 ≤ (545824946076874584421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545824946076874584421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P02AtanMagnitude = N3.frac (545824946076874584421) (354728662912500000000) := rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (545824946076874584421 : Int) * 354728662912500000000 = (545824946076874584421 : Int) * 354728662912500000000 := rfl
  have hBridge11 : q11EdgeS004G029082P02AtanArgument = q11EdgeS004G029082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082P02AtanMagnitude = q11EdgeS004G029082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G029082P02AtanMagnitude = N3.frac (545824946076874584421) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (1 : Int) * 354728662912500000000 < (545824946076874584421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191096283164374584420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 354728662912500000000 * (545824946076874584421 : Int) = (354728662912500000000 : Int) * 1 * (545824946076874584421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082P02AtanMagnitude) = N3.frac (354728662912500000000) (545824946076874584421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082P02AtanReduced = N3.frac (354728662912500000000) (545824946076874584421) := rfl
  have hInt14 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (354728662912500000000 : Int) * 545824946076874584421 = (354728662912500000000 : Int) * 545824946076874584421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082P02AtanMagnitude) = q11EdgeS004G029082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082P02AtanIndex_exact : atIdx q11EdgeS004G029082P02AtanReduced = q11EdgeS004G029082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G029082P02AtanReduced = N3.frac (354728662912500000000) (545824946076874584421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (545824946076874584421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545824946076874584420 rfl
  have hInt12 : (1 : Int) * 545824946076874584421 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2292004357223125415579 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (545824946076874584421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545824946076874584420 rfl
  have hInt24 : (3 : Int) * 545824946076874584421 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1200354465069376246737 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (545824946076874584421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545824946076874584420 rfl
  have hInt36 : (5 : Int) * 545824946076874584421 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108704572915627077895 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G029082P02AtanIndex]
theorem q11EdgeS004G029082P02AtanRatio_exact : (q11EdgeS004G029082P02AtanReduced - (q11EdgeS004G029082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082P02AtanReduced * ((q11EdgeS004G029082P02AtanIndex : Rat) / 4)) = q11EdgeS004G029082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G029082P02AtanReduced = N3.frac (354728662912500000000) (545824946076874584421) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G029082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G029082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2183299784307498337684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((354728662912500000000 : Int) * 4 - (3 : Int) * 545824946076874584421) * (2183299784307498337684 : Int) = (-218560186580623753263 : Int) * 545824946076874584421 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082P02AtanReduced - ((q11EdgeS004G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-218560186580623753263) (2183299784307498337684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354728662912500000000 : Int) * (3 : Int) * (545824946076874584421 : Int) = (266046497184375000000 : Int) * 545824946076874584421 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082P02AtanReduced * ((q11EdgeS004G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (266046497184375000000) (545824946076874584421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 545824946076874584421 + (266046497184375000000 : Int) * 1) * (545824946076874584421 : Int) = (811871443261249584421 : Int) * 1 * 545824946076874584421 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082P02AtanReduced * ((q11EdgeS004G029082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (811871443261249584421) (545824946076874584421) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183299784307498337684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (545824946076874584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3247485773044998337684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (811871443261249584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-218560186580623753263 : Int) * 545824946076874584421 * (3247485773044998337684 : Int) = (-218560186580623753263 : Int) * 2183299784307498337684 * (811871443261249584421 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P02AtanReduced - ((q11EdgeS004G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P02AtanReduced * ((q11EdgeS004G029082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-218560186580623753263) (3247485773044998337684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082P02AtanRatio = N3.frac (-218560186580623753263) (3247485773044998337684) := rfl
  have hInt35 : (3247485773044998337684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3247485773044998337684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-218560186580623753263 : Int) * 3247485773044998337684 = (-218560186580623753263 : Int) * 3247485773044998337684 := rfl
  have hBridge38 : ((q11EdgeS004G029082P02AtanReduced - ((q11EdgeS004G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P02AtanReduced * ((q11EdgeS004G029082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082P02AtanDown_exact : rdn q11EdgeS004G029082P02AtanRatio = q11EdgeS004G029082P02AtanDown := by
  have hBridge1 : q11EdgeS004G029082P02AtanRatio = N3.frac (-218560186580623753263) (3247485773044998337684) := rfl
  have hInt2 : 0 < (3247485773044998337684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-73998620259 : Int) * 3247485773044998337684 ≤ (-218560186580623753263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1773995697952844107068 rfl
  have hInt4 : (-218560186580623753263 : Int) * 1099511627776 < ((-73998620259 : Int)+1) * 3247485773044998337684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1473490075092154230615 rfl
  have hBridge5 : (rdn q11EdgeS004G029082P02AtanRatio) = N3.frac (-73998620259) 1099511627776 := root129_rdn_cert (-73998620259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73998620259 : Int) * 1099511627776 = (-73998620259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082P02AtanRatio) = q11EdgeS004G029082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082P02AtanUp_exact : rup q11EdgeS004G029082P02AtanRatio = q11EdgeS004G029082P02AtanUp := by
  have hBridge1 : q11EdgeS004G029082P02AtanRatio = N3.frac (-218560186580623753263) (3247485773044998337684) := rfl
  have hInt2 : 0 < (3247485773044998337684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-73998620258 : Int)-1) * 3247485773044998337684 < (-218560186580623753263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1773995697952844107067 rfl
  have hInt4 : (-218560186580623753263 : Int) * 1099511627776 ≤ (-73998620258 : Int) * 3247485773044998337684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1473490075092154230616 rfl
  have hBridge5 : (rup q11EdgeS004G029082P02AtanRatio) = N3.frac (-73998620258) 1099511627776 := root129_rup_cert (-73998620258 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P02AtanUp = N3.frac (-36999310129) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73998620258 : Int) * 549755813888 = (-36999310129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082P02AtanRatio) = q11EdgeS004G029082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082P02AtanH0 : Rat := ((992669253163537522375953115762921545034110694270304352293710152783792118683878719799816911252289758525852247351143499193637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G029082P02AtanH1 : Rat := ((820127313654311585646299928992294119069619961337498415343556035922837684863796090540597073312189449 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G029082P02AtanH2 : Rat := ((135608610237250095988465734515358983439640575185454387214132861802523616277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G029082P02AtanH3 : Rat := ((16020091569763024941535730036252473208125784800695 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G029082P02AtanH4 : Rat := ((13248901853558799754724207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G029082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P02AtanP1 : Rat := ((5475795800235685227081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G029082P02AtanP2 : Rat := ((29984339645878768353199919645864222535780561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G029082P02AtanP3 : Rat := ((164188121105743312955937805202281316606419008036282759166870572441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G029082P02AtanP4 : Rat := ((899060623999417303569019660315187634858311872488870900469627445697392673037893545474721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G029082P02AtanP5 : Rat := ((4923072389053283780657451091674676237567016228219399368461661849536987964054330705712147784354913818830119401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G029082P02AtanP6 : Rat := ((26957739112234232736282416292950592664045267098643765463048521677160185400870014513166523644347181332887847611983477384787028698481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G029082P02AtanH6_exact : hsum (-q11EdgeS004G029082P02AtanDown ^ 2) 6 0 = q11EdgeS004G029082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge8 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (-5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082P02AtanH5_exact : hsum (-q11EdgeS004G029082P02AtanDown ^ 2) 5 1 = q11EdgeS004G029082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge8 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (-5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5475795800235685227081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH6)) = q11EdgeS004G029082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P02AtanDown ^ 2) 5 0 q11EdgeS004G029082P02AtanH6 q11EdgeS004G029082P02AtanH5 q11EdgeS004G029082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d0ef1505087d019e : q11EdgeS004G029082P02AtanH4 = N3.frac (13248901853558799754724207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanH4_exact : hsum (-q11EdgeS004G029082P02AtanDown ^ 2) 4 2 = q11EdgeS004G029082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge8 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (-5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P02AtanH4 = N3.frac (13248901853558799754724207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0ef1505087d019e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5475795800235685227081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5475795800235685227081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH5) = N3.frac (-5475795800235685227081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5475795800235685227081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248901853558799754724207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH5)) = N3.frac (13248901853558799754724207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248901853558799754724207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248901853558799754724207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH5)) = q11EdgeS004G029082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P02AtanDown ^ 2) 4 1 q11EdgeS004G029082P02AtanH5 q11EdgeS004G029082P02AtanH4 q11EdgeS004G029082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03b16123a470bbab : q11EdgeS004G029082P02AtanH3 = N3.frac (16020091569763024941535730036252473208125784800695) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanH3_exact : hsum (-q11EdgeS004G029082P02AtanDown ^ 2) 3 3 = q11EdgeS004G029082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge8 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (-5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P02AtanH3 = N3.frac (16020091569763024941535730036252473208125784800695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03b16123a470bbab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P02AtanH4 = N3.frac (13248901853558799754724207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0ef1505087d019e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5475795800235685227081 : Int) * (13248901853558799754724207 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8060920125272451243543303375234286869924738863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH4) = N3.frac (-8060920125272451243543303375234286869924738863) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8060920125272451243543303375234286869924738863 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16020091569763024941535730036252473208125784800695 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH4)) = N3.frac (16020091569763024941535730036252473208125784800695) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16020091569763024941535730036252473208125784800695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16020091569763024941535730036252473208125784800695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH4)) = q11EdgeS004G029082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P02AtanDown ^ 2) 3 2 q11EdgeS004G029082P02AtanH4 q11EdgeS004G029082P02AtanH3 q11EdgeS004G029082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c2a26351d6ab4fc : q11EdgeS004G029082P02AtanH2 = N3.frac (135608610237250095988465734515358983439640575185454387214132861802523616277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanH2_exact : hsum (-q11EdgeS004G029082P02AtanDown ^ 2) 2 4 = q11EdgeS004G029082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge8 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (-5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P02AtanH2 = N3.frac (135608610237250095988465734515358983439640575185454387214132861802523616277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c2a26351d6ab4fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P02AtanH3 = N3.frac (16020091569763024941535730036252473208125784800695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03b16123a470bbab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5475795800235685227081 : Int) * (16020091569763024941535730036252473208125784800695 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-87722750137099477889634608369148455815136974793654512246163139401621295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH3) = N3.frac (-87722750137099477889634608369148455815136974793654512246163139401621295) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-87722750137099477889634608369148455815136974793654512246163139401621295 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135608610237250095988465734515358983439640575185454387214132861802523616277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH3)) = N3.frac (135608610237250095988465734515358983439640575185454387214132861802523616277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135608610237250095988465734515358983439640575185454387214132861802523616277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135608610237250095988465734515358983439640575185454387214132861802523616277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH3)) = q11EdgeS004G029082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P02AtanDown ^ 2) 2 3 q11EdgeS004G029082P02AtanH3 q11EdgeS004G029082P02AtanH2 q11EdgeS004G029082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28ac2b2c9e2963b2 : q11EdgeS004G029082P02AtanH1 = N3.frac (820127313654311585646299928992294119069619961337498415343556035922837684863796090540597073312189449) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanH1_exact : hsum (-q11EdgeS004G029082P02AtanDown ^ 2) 1 5 = q11EdgeS004G029082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge8 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (-5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P02AtanH1 = N3.frac (820127313654311585646299928992294119069619961337498415343556035922837684863796090540597073312189449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28ac2b2c9e2963b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P02AtanH2 = N3.frac (135608610237250095988465734515358983439640575185454387214132861802523616277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c2a26351d6ab4fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5475795800235685227081 : Int) * (135608610237250095988465734515358983439640575185454387214132861802523616277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-742565058412932025261142627661148350807093256604300362018327696238969853916840406081110052797437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH2) = N3.frac (-742565058412932025261142627661148350807093256604300362018327696238969853916840406081110052797437) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-742565058412932025261142627661148350807093256604300362018327696238969853916840406081110052797437 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820127313654311585646299928992294119069619961337498415343556035922837684863796090540597073312189449 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH2)) = N3.frac (820127313654311585646299928992294119069619961337498415343556035922837684863796090540597073312189449) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820127313654311585646299928992294119069619961337498415343556035922837684863796090540597073312189449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820127313654311585646299928992294119069619961337498415343556035922837684863796090540597073312189449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH2)) = q11EdgeS004G029082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P02AtanDown ^ 2) 1 4 q11EdgeS004G029082P02AtanH2 q11EdgeS004G029082P02AtanH1 q11EdgeS004G029082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_45b542d944e4d0c8 : q11EdgeS004G029082P02AtanH0 = N3.frac (992669253163537522375953115762921545034110694270304352293710152783792118683878719799816911252289758525852247351143499193637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanH0_exact : hsum (-q11EdgeS004G029082P02AtanDown ^ 2) 0 6 = q11EdgeS004G029082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge8 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (-5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P02AtanH0 = N3.frac (992669253163537522375953115762921545034110694270304352293710152783792118683878719799816911252289758525852247351143499193637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45b542d944e4d0c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P02AtanH1 = N3.frac (820127313654311585646299928992294119069619961337498415343556035922837684863796090540597073312189449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28ac2b2c9e2963b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5475795800235685227081 : Int) * (820127313654311585646299928992294119069619961337498415343556035922837684863796090540597073312189449 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1496949899922284641575765458238026582826035968946700146093699484357215792605140132596549760563306576970473858364285756123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH1) = N3.frac (-1496949899922284641575765458238026582826035968946700146093699484357215792605140132596549760563306576970473858364285756123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1496949899922284641575765458238026582826035968946700146093699484357215792605140132596549760563306576970473858364285756123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992669253163537522375953115762921545034110694270304352293710152783792118683878719799816911252289758525852247351143499193637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH1)) = N3.frac (992669253163537522375953115762921545034110694270304352293710152783792118683878719799816911252289758525852247351143499193637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992669253163537522375953115762921545034110694270304352293710152783792118683878719799816911252289758525852247351143499193637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992669253163537522375953115762921545034110694270304352293710152783792118683878719799816911252289758525852247351143499193637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P02AtanDown ^ 2)) * q11EdgeS004G029082P02AtanH1)) = q11EdgeS004G029082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P02AtanDown ^ 2) 0 5 q11EdgeS004G029082P02AtanH1 q11EdgeS004G029082P02AtanH0 q11EdgeS004G029082P02AtanH1_exact hBridge33
theorem q11EdgeS004G029082P02AtanP0_exact : (q11EdgeS004G029082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9da02091aaebe548 : q11EdgeS004G029082P02AtanP1 = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanP1_exact : (q11EdgeS004G029082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G029082P02AtanP1 = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9da02091aaebe548
  have hBridge2 : q11EdgeS004G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge10 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5475795800235685227081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P02AtanP0 * (q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5475795800235685227081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5475795800235685227081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P02AtanP0 * (q11EdgeS004G029082P02AtanDown ^ 2)) = q11EdgeS004G029082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02AtanDown ^ 2) 0 q11EdgeS004G029082P02AtanP0 q11EdgeS004G029082P02AtanP1 q11EdgeS004G029082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1b2ec6f46e5146ea : q11EdgeS004G029082P02AtanP2 = N3.frac (29984339645878768353199919645864222535780561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanP2_exact : (q11EdgeS004G029082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G029082P02AtanP2 = N3.frac (29984339645878768353199919645864222535780561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b2ec6f46e5146ea
  have hBridge2 : q11EdgeS004G029082P02AtanP1 = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9da02091aaebe548
  have hBridge3 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge10 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5475795800235685227081 : Int) * (5475795800235685227081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29984339645878768353199919645864222535780561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P02AtanP1 * (q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (29984339645878768353199919645864222535780561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29984339645878768353199919645864222535780561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29984339645878768353199919645864222535780561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P02AtanP1 * (q11EdgeS004G029082P02AtanDown ^ 2)) = q11EdgeS004G029082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02AtanDown ^ 2) 1 q11EdgeS004G029082P02AtanP1 q11EdgeS004G029082P02AtanP2 q11EdgeS004G029082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d378dec08937eeca : q11EdgeS004G029082P02AtanP3 = N3.frac (164188121105743312955937805202281316606419008036282759166870572441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanP3_exact : (q11EdgeS004G029082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G029082P02AtanP3 = N3.frac (164188121105743312955937805202281316606419008036282759166870572441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d378dec08937eeca
  have hBridge2 : q11EdgeS004G029082P02AtanP2 = N3.frac (29984339645878768353199919645864222535780561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b2ec6f46e5146ea
  have hBridge3 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge10 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29984339645878768353199919645864222535780561 : Int) * (5475795800235685227081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (164188121105743312955937805202281316606419008036282759166870572441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P02AtanP2 * (q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (164188121105743312955937805202281316606419008036282759166870572441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164188121105743312955937805202281316606419008036282759166870572441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (164188121105743312955937805202281316606419008036282759166870572441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P02AtanP2 * (q11EdgeS004G029082P02AtanDown ^ 2)) = q11EdgeS004G029082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02AtanDown ^ 2) 2 q11EdgeS004G029082P02AtanP2 q11EdgeS004G029082P02AtanP3 q11EdgeS004G029082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31c6d8be6ae3bd45 : q11EdgeS004G029082P02AtanP4 = N3.frac (899060623999417303569019660315187634858311872488870900469627445697392673037893545474721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanP4_exact : (q11EdgeS004G029082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G029082P02AtanP4 = N3.frac (899060623999417303569019660315187634858311872488870900469627445697392673037893545474721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31c6d8be6ae3bd45
  have hBridge2 : q11EdgeS004G029082P02AtanP3 = N3.frac (164188121105743312955937805202281316606419008036282759166870572441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d378dec08937eeca
  have hBridge3 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge10 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164188121105743312955937805202281316606419008036282759166870572441 : Int) * (5475795800235685227081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (899060623999417303569019660315187634858311872488870900469627445697392673037893545474721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P02AtanP3 * (q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (899060623999417303569019660315187634858311872488870900469627445697392673037893545474721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (899060623999417303569019660315187634858311872488870900469627445697392673037893545474721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (899060623999417303569019660315187634858311872488870900469627445697392673037893545474721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P02AtanP3 * (q11EdgeS004G029082P02AtanDown ^ 2)) = q11EdgeS004G029082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02AtanDown ^ 2) 3 q11EdgeS004G029082P02AtanP3 q11EdgeS004G029082P02AtanP4 q11EdgeS004G029082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0d95ff9772b809d9 : q11EdgeS004G029082P02AtanP5 = N3.frac (4923072389053283780657451091674676237567016228219399368461661849536987964054330705712147784354913818830119401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanP5_exact : (q11EdgeS004G029082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G029082P02AtanP5 = N3.frac (4923072389053283780657451091674676237567016228219399368461661849536987964054330705712147784354913818830119401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d95ff9772b809d9
  have hBridge2 : q11EdgeS004G029082P02AtanP4 = N3.frac (899060623999417303569019660315187634858311872488870900469627445697392673037893545474721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31c6d8be6ae3bd45
  have hBridge3 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge10 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (899060623999417303569019660315187634858311872488870900469627445697392673037893545474721 : Int) * (5475795800235685227081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4923072389053283780657451091674676237567016228219399368461661849536987964054330705712147784354913818830119401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P02AtanP4 * (q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (4923072389053283780657451091674676237567016228219399368461661849536987964054330705712147784354913818830119401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4923072389053283780657451091674676237567016228219399368461661849536987964054330705712147784354913818830119401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4923072389053283780657451091674676237567016228219399368461661849536987964054330705712147784354913818830119401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P02AtanP4 * (q11EdgeS004G029082P02AtanDown ^ 2)) = q11EdgeS004G029082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02AtanDown ^ 2) 4 q11EdgeS004G029082P02AtanP4 q11EdgeS004G029082P02AtanP5 q11EdgeS004G029082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_054941ac10324a26 : q11EdgeS004G029082P02AtanP6 = N3.frac (26957739112234232736282416292950592664045267098643765463048521677160185400870014513166523644347181332887847611983477384787028698481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanP6_exact : (q11EdgeS004G029082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G029082P02AtanP6 = N3.frac (26957739112234232736282416292950592664045267098643765463048521677160185400870014513166523644347181332887847611983477384787028698481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_054941ac10324a26
  have hBridge2 : q11EdgeS004G029082P02AtanP5 = N3.frac (4923072389053283780657451091674676237567016228219399368461661849536987964054330705712147784354913818830119401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d95ff9772b809d9
  have hBridge3 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73998620259 : Int) * (-73998620259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5475795800235685227081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P02AtanDown ^ 2) = (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanDown) := pow_two q11EdgeS004G029082P02AtanDown
  have hBridge10 : (q11EdgeS004G029082P02AtanDown ^ 2) = N3.frac (5475795800235685227081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4923072389053283780657451091674676237567016228219399368461661849536987964054330705712147784354913818830119401 : Int) * (5475795800235685227081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26957739112234232736282416292950592664045267098643765463048521677160185400870014513166523644347181332887847611983477384787028698481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P02AtanP5 * (q11EdgeS004G029082P02AtanDown ^ 2)) = N3.frac (26957739112234232736282416292950592664045267098643765463048521677160185400870014513166523644347181332887847611983477384787028698481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26957739112234232736282416292950592664045267098643765463048521677160185400870014513166523644347181332887847611983477384787028698481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26957739112234232736282416292950592664045267098643765463048521677160185400870014513166523644347181332887847611983477384787028698481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P02AtanP5 * (q11EdgeS004G029082P02AtanDown ^ 2)) = q11EdgeS004G029082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P02AtanDown ^ 2) 5 q11EdgeS004G029082P02AtanP5 q11EdgeS004G029082P02AtanP6 q11EdgeS004G029082P02AtanP5_exact hBridge19
def q11EdgeS004G029082P02AtanSeries : QI := ⟨((-1154439552750061714105494728711068399698847838545379014027122319314345248146471799736471138787927436116207485038418640458262403598788397609300685627731426164019 : Rat) / (5005 * 2 ^ 520)), ((-1154439552734435826587828489885171135024191767610945279651884368253940465713670712963786407236988325756553840045044281444396241681699680530310456930266016367309 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G029082P02AtanShifted : QI := ⟨((944172522960067387719005950962417242200405187888438672670482515678891310340142624637320925418734463787069767013899108026920034610845521457796463197409753307966917993099011901 : Rat) / (477313995361328125 * 2 ^ 520)), ((944172522961557588480309413464932473856136224807473146175641389513407206586080995492585260418523868144034865442065464021878611379372161198380657998018836550178352024184838339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G029082P02AtanPositive : QI := ⟨((1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G029082P02AtanValue : QI := ⟨((1093459072589 : Rat) / 1099511627776), ((1093459072591 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bcfbc9504eb31f97 : q11EdgeS004G029082P02AtanSeries.lo = N3.frac (-1154439552750061714105494728711068399698847838545379014027122319314345248146471799736471138787927436116207485038418640458262403598788397609300685627731426164019) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a2ddedb46124565 : q11EdgeS004G029082P02AtanSeries.hi = N3.frac (-1154439552734435826587828489885171135024191767610945279651884368253940465713670712963786407236988325756553840045044281444396241681699680530310456930266016367309) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanSeries_exact : atser q11EdgeS004G029082P02AtanRatio = q11EdgeS004G029082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082P02AtanRatio q11EdgeS004G029082P02AtanDown q11EdgeS004G029082P02AtanUp q11EdgeS004G029082P02AtanH0 q11EdgeS004G029082P02AtanP6 q11EdgeS004G029082P02AtanSeries
    q11EdgeS004G029082P02AtanDown_exact q11EdgeS004G029082P02AtanUp_exact q11EdgeS004G029082P02AtanH0_exact q11EdgeS004G029082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P02AtanDown = N3.frac (-73998620259) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082P02AtanUp = N3.frac (-36999310129) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G029082P02AtanH0 = N3.frac (992669253163537522375953115762921545034110694270304352293710152783792118683878719799816911252289758525852247351143499193637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45b542d944e4d0c8
  have hBridge7 : q11EdgeS004G029082P02AtanP6 = N3.frac (26957739112234232736282416292950592664045267098643765463048521677160185400870014513166523644347181332887847611983477384787028698481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_054941ac10324a26
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-73998620259 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73998620258 rfl
  have hBridge11 : q11EdgeS004G029082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-73998620259 : Int) * (992669253163537522375953115762921545034110694270304352293710152783792118683878719799816911252289758525852247351143499193637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-73456155107633747543395870046528298483388724467079098865737213230060704720485400251677716113484493985389348086079006426246417072091983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanH0) = N3.frac (-73456155107633747543395870046528298483388724467079098865737213230060704720485400251677716113484493985389348086079006426246417072091983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G029082P02AtanDown) = N3.frac (73998620259) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-73998620259) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (73998620259 : Int) * (26957739112234232736282416292950592664045267098643765463048521677160185400870014513166523644347181332887847611983477384787028698481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1994835499607412769312389014641005405195676882818766694417986852079506352993015892179628338789191843409381303275025320779169760247830529126579 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G029082P02AtanDown) * q11EdgeS004G029082P02AtanP6) = N3.frac (1994835499607412769312389014641005405195676882818766694417986852079506352993015892179628338789191843409381303275025320779169760247830529126579) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1994835499607412769312389014641005405195676882818766694417986852079506352993015892179628338789191843409381303275025320779169760247830529126579 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1994835499607412769312389014641005405195676882818766694417986852079506352993015892179628338789191843409381303275025320779169760247830529126579 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G029082P02AtanDown) * q11EdgeS004G029082P02AtanP6) / (13 : Rat)) = N3.frac (1994835499607412769312389014641005405195676882818766694417986852079506352993015892179628338789191843409381303275025320779169760247830529126579) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-73456155107633747543395870046528298483388724467079098865737213230060704720485400251677716113484493985389348086079006426246417072091983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1994835499607412769312389014641005405195676882818766694417986852079506352993015892179628338789191843409381303275025320779169760247830529126579 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1154439552750061714105494728711068399698847838545379014027122319314345248146471799736471138787927436116207485038418640458262403598788397609300685627731426164019 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanH0) - (((-q11EdgeS004G029082P02AtanDown) * q11EdgeS004G029082P02AtanP6) / (13 : Rat))) = N3.frac (-1154439552750061714105494728711068399698847838545379014027122319314345248146471799736471138787927436116207485038418640458262403598788397609300685627731426164019) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-73456155107633747543395870046528298483388724467079098865737213230060704720485400251677716113484493985389348086079006426246417072091983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1994835499607412769312389014641005405195676882818766694417986852079506352993015892179628338789191843409381303275025320779169760247830529126579 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1154439552750060178082160031003236029159306564971217013355922548863990546296595698516579334165690457802386617360699215234658881829291397648585294798223998698189 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanH0) + (((-q11EdgeS004G029082P02AtanDown) * q11EdgeS004G029082P02AtanP6) / (13 : Rat))) = N3.frac (-1154439552750060178082160031003236029159306564971217013355922548863990546296595698516579334165690457802386617360699215234658881829291397648585294798223998698189) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36999310129 : Int) * 1099511627776 - (-73998620259 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G029082P02AtanUp - q11EdgeS004G029082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1154439552750060178082160031003236029159306564971217013355922548863990546296595698516579334165690457802386617360699215234658881829291397648585294798223998698189 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1154439552734435826587828489885171135024191767610945279651884368253940465713670712963786407236988325756553840045044281444396241681699680530310456930266016367309 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanH0) + (((-q11EdgeS004G029082P02AtanDown) * q11EdgeS004G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P02AtanUp - q11EdgeS004G029082P02AtanDown)) = N3.frac (-1154439552734435826587828489885171135024191767610945279651884368253940465713670712963786407236988325756553840045044281444396241681699680530310456930266016367309) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G029082P02AtanSeries.lo = N3.frac (-1154439552750061714105494728711068399698847838545379014027122319314345248146471799736471138787927436116207485038418640458262403598788397609300685627731426164019) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcfbc9504eb31f97
  have hBridge53 : q11EdgeS004G029082P02AtanSeries.hi = N3.frac (-1154439552734435826587828489885171135024191767610945279651884368253940465713670712963786407236988325756553840045044281444396241681699680530310456930266016367309) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a2ddedb46124565
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1154439552750061714105494728711068399698847838545379014027122319314345248146471799736471138787927436116207485038418640458262403598788397609300685627731426164019 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1154439552750061714105494728711068399698847838545379014027122319314345248146471799736471138787927436116207485038418640458262403598788397609300685627731426164019 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanH0) - (((-q11EdgeS004G029082P02AtanDown) * q11EdgeS004G029082P02AtanP6) / (13 : Rat))) = q11EdgeS004G029082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1154439552734435826587828489885171135024191767610945279651884368253940465713670712963786407236988325756553840045044281444396241681699680530310456930266016367309 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1154439552734435826587828489885171135024191767610945279651884368253940465713670712963786407236988325756553840045044281444396241681699680530310456930266016367309 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G029082P02AtanDown * q11EdgeS004G029082P02AtanH0) + (((-q11EdgeS004G029082P02AtanDown) * q11EdgeS004G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P02AtanUp - q11EdgeS004G029082P02AtanDown)) = q11EdgeS004G029082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fb912a697a1770e0 : q11EdgeS004G029082P02AtanShifted.lo = N3.frac (944172522960067387719005950962417242200405187888438672670482515678891310340142624637320925418734463787069767013899108026920034610845521457796463197409753307966917993099011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e149ccf3a514abc0 : q11EdgeS004G029082P02AtanShifted.hi = N3.frac (944172522961557588480309413464932473856136224807473146175641389513407206586080995492585260418523868144034865442065464021878611379372161198380657998018836550178352024184838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanShifted_exact : atanS q11EdgeS004G029082P02AtanReduced = q11EdgeS004G029082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082P02AtanReduced q11EdgeS004G029082P02AtanRatio q11EdgeS004G029082P02AtanIndex q11EdgeS004G029082P02AtanSeries q11EdgeS004G029082P02AtanShifted
    q11EdgeS004G029082P02AtanIndex_exact q11EdgeS004G029082P02AtanRatio_exact q11EdgeS004G029082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082P02AtanSeries.lo = N3.frac (-1154439552750061714105494728711068399698847838545379014027122319314345248146471799736471138787927436116207485038418640458262403598788397609300685627731426164019) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcfbc9504eb31f97
  have hBridge9 : q11EdgeS004G029082P02AtanSeries.hi = N3.frac (-1154439552734435826587828489885171135024191767610945279651884368253940465713670712963786407236988325756553840045044281444396241681699680530310456930266016367309) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a2ddedb46124565
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1154439552750061714105494728711068399698847838545379014027122319314345248146471799736471138787927436116207485038418640458262403598788397609300685627731426164019 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (944172522960067387719005950962417242200405187888438672670482515678891310340142624637320925418734463787069767013899108026920034610845521457796463197409753307966917993099011901 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G029082P02AtanSeries.lo) = N3.frac (944172522960067387719005950962417242200405187888438672670482515678891310340142624637320925418734463787069767013899108026920034610845521457796463197409753307966917993099011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1154439552734435826587828489885171135024191767610945279651884368253940465713670712963786407236988325756553840045044281444396241681699680530310456930266016367309 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (944172522961557588480309413464932473856136224807473146175641389513407206586080995492585260418523868144034865442065464021878611379372161198380657998018836550178352024184838339 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G029082P02AtanSeries.hi) = N3.frac (944172522961557588480309413464932473856136224807473146175641389513407206586080995492585260418523868144034865442065464021878611379372161198380657998018836550178352024184838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082P02AtanShifted.lo = N3.frac (944172522960067387719005950962417242200405187888438672670482515678891310340142624637320925418734463787069767013899108026920034610845521457796463197409753307966917993099011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb912a697a1770e0
  have hBridge21 : q11EdgeS004G029082P02AtanShifted.hi = N3.frac (944172522961557588480309413464932473856136224807473146175641389513407206586080995492585260418523868144034865442065464021878611379372161198380657998018836550178352024184838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e149ccf3a514abc0
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (944172522960067387719005950962417242200405187888438672670482515678891310340142624637320925418734463787069767013899108026920034610845521457796463197409753307966917993099011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (944172522960067387719005950962417242200405187888438672670482515678891310340142624637320925418734463787069767013899108026920034610845521457796463197409753307966917993099011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G029082P02AtanSeries.lo) = q11EdgeS004G029082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (944172522961557588480309413464932473856136224807473146175641389513407206586080995492585260418523868144034865442065464021878611379372161198380657998018836550178352024184838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (944172522961557588480309413464932473856136224807473146175641389513407206586080995492585260418523868144034865442065464021878611379372161198380657998018836550178352024184838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G029082P02AtanSeries.hi) = q11EdgeS004G029082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ded6674d733fc488 : q11EdgeS004G029082P02AtanPositive.lo = N3.frac (1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea8ec76a39f3c1cc : q11EdgeS004G029082P02AtanPositive.hi = N3.frac (1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P02AtanPositive_exact : atanP q11EdgeS004G029082P02AtanMagnitude = q11EdgeS004G029082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082P02AtanMagnitude q11EdgeS004G029082P02AtanReduced q11EdgeS004G029082P02AtanShifted q11EdgeS004G029082P02AtanPositive
    q11EdgeS004G029082P02AtanReduced_exact q11EdgeS004G029082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P02AtanMagnitude = N3.frac (545824946076874584421) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (1 : Int) * 354728662912500000000 < (545824946076874584421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191096283164374584420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS004G029082P02AtanShifted.lo = N3.frac (944172522960067387719005950962417242200405187888438672670482515678891310340142624637320925418734463787069767013899108026920034610845521457796463197409753307966917993099011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb912a697a1770e0
  have hBridge24 : q11EdgeS004G029082P02AtanShifted.hi = N3.frac (944172522961557588480309413464932473856136224807473146175641389513407206586080995492585260418523868144034865442065464021878611379372161198380657998018836550178352024184838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e149ccf3a514abc0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (944172522961557588480309413464932473856136224807473146175641389513407206586080995492585260418523868144034865442065464021878611379372161198380657998018836550178352024184838339 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P02AtanShifted.hi) = N3.frac (1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (944172522960067387719005950962417242200405187888438672670482515678891310340142624637320925418734463787069767013899108026920034610845521457796463197409753307966917993099011901 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P02AtanShifted.lo) = N3.frac (1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082P02AtanPositive.lo = N3.frac (1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ded6674d733fc488
  have hBridge46 : q11EdgeS004G029082P02AtanPositive.hi = N3.frac (1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea8ec76a39f3c1cc
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P02AtanShifted.hi) = q11EdgeS004G029082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P02AtanShifted.lo) = q11EdgeS004G029082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082P02AtanValue_exact : atanI q11EdgeS004G029082P02AtanArgument = q11EdgeS004G029082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082P02AtanArgument q11EdgeS004G029082P02AtanMagnitude q11EdgeS004G029082P02AtanPositive q11EdgeS004G029082P02AtanValue
    q11EdgeS004G029082P02AtanMagnitude_exact q11EdgeS004G029082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P02AtanArgument = N3.frac (545824946076874584421) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (0 : Int) * 354728662912500000000 ≤ (545824946076874584421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545824946076874584421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P02AtanPositive.lo = N3.frac (1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ded6674d733fc488
  have hBridge10 : q11EdgeS004G029082P02AtanPositive.hi = N3.frac (1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea8ec76a39f3c1cc
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1093459072589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1521509693659035801102037253780975483804703656136158568570373389320615662370500019875508006474933694278904343423603885342055567058029262323929877403256875215890961025441202176 rfl
  have hInt13 : (1629313363534053181516687100742334021358245198962740915811889980116883588323330299241704289325908059798929226335473768690369079227264738291297538888493935021319972390498051901 : Int) * 1099511627776 < ((1093459072589 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 116822305592983204839564189481237891879725687908395358566013940411499302730039594843568674734181336375114441982239930198057669843186376899261050655225812784109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G029082P02AtanPositive.lo) = N3.frac (1093459072589) 1099511627776 := root129_rdn_cert (1093459072589 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1093459072591 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1521670768187646699481415820932016242599555875465115975554011093375439121288105516037366643368700053178124140967102525345234788582734966139807409217146740086401430671016853503 rfl
  have hInt17 : (1629313363535543382286182223241109348043684243098086456195471000671622254204950606745629199151200162229489708169685699838597749922820597109582299873609096459647361061876291779 : Int) * 1099511627776 ≤ (1093459072591 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 116661231064372306460185622330197133084873468579437951582376236356675843812434098681710037840414977475894644438741290194878448318480673083383518841335947913598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G029082P02AtanPositive.hi) = N3.frac (1093459072591) 1099511627776 := root129_rup_cert (1093459072591 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082P02AtanValue.lo = N3.frac (1093459072589) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G029082P02AtanValue.hi = N3.frac (1093459072591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1093459072589 : Int) * 1099511627776 = (1093459072589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082P02AtanPositive.lo) = q11EdgeS004G029082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1093459072591 : Int) * 1099511627776 = (1093459072591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082P02AtanPositive.hi) = q11EdgeS004G029082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082P02 : EV := ⟨⟨((30922770131 : Rat) / 137438953472), ((247382161589 : Rat) / 1099511627776)⟩, ⟨((565312297513 : Rat) / 1099511627776), ((565312297897 : Rat) / 1099511627776)⟩, ⟨((1093459072589 : Rat) / 1099511627776), ((1093459072591 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G029082P02AtU_exact : edge q11EdgeS004G029082P02U q11EdgeS004G029082Y = q11EdgeS004G029082P02 := by
  refine q11Edge082_exact q11EdgeS004G029082P02U q11EdgeS004G029082Y q11EdgeS004G029082P02LogArgument q11EdgeS004G029082P02AtanArgument q11EdgeS004G029082P02LogValue q11EdgeS004G029082P02AtanValue q11EdgeS004G029082P02
    q11EdgeS004G029082P02LogArgument_exact q11EdgeS004G029082P02AtanArgument_exact q11EdgeS004G029082P02LogValue_exact q11EdgeS004G029082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P02U = N3.frac (545824946076874584421) (389284149374231645000) := rfl
  have hBridge5 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (389284149374231645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389284149374231644999 rfl
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (545824946076874584421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545824946076874584421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082P02LogValue.lo = N3.frac (565312297513) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G029082P02LogValue.hi = N3.frac (565312297897) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (565312297513 : Int) * (1099511627776 : Int) = (565312297513 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.lo) = N3.frac (565312297513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (565312297897 : Int) * (1099511627776 : Int) = (565312297897 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.hi) = N3.frac (565312297897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082P02AtanValue.lo = N3.frac (1093459072589) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082P02AtanValue.hi = N3.frac (1093459072591) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((565312297513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-534199330263 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.lo) - (1 : Rat)) = N3.frac (-534199330263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (545824946076874584421 : Int) * (-534199330263 : Int) * (428022448745856967783240171520000 : Int) = (-291579320635104492309944653632723 : Int) * 389284149374231645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.lo) - (1 : Rat))) = N3.frac (-291579320635104492309944653632723) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (1093459072589 : Int) * (2675140304661606048645251072 : Int) = (2424257967306489060346640625 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082P02AtanValue.lo) = N3.frac (2424257967306489060346640625) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-291579320635104492309944653632723 : Int) * 2675140304661606048645251072 + (2424257967306489060346640625 : Int) * 428022448745856967783240171520000) * (428022448745856967783240171520000 : Int) = (96301954133933757345517846367277 : Int) * 428022448745856967783240171520000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P02AtanValue.lo)) = N3.frac (96301954133933757345517846367277) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((565312297897 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-534199329879 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.hi) - (1 : Rat)) = N3.frac (-534199329879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (545824946076874584421 : Int) * (-534199329879 : Int) * (428022448745856967783240171520000 : Int) = (-291579320425507713016424813215059 : Int) * 389284149374231645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.hi) - (1 : Rat))) = N3.frac (-291579320425507713016424813215059) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (1093459072591 : Int) * (2675140304661606048645251072 : Int) = (2424257967310923168633046875 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082P02AtanValue.hi) = N3.frac (2424257967310923168633046875) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-291579320425507713016424813215059 : Int) * 2675140304661606048645251072 + (2424257967310923168633046875 : Int) * 428022448745856967783240171520000) * (428022448745856967783240171520000 : Int) = (96301954344239993964862686784941 : Int) * 428022448745856967783240171520000 * 2675140304661606048645251072 := rfl
  have hBridge77 : ((q11EdgeS004G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P02AtanValue.hi)) = N3.frac (96301954344239993964862686784941) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (428022448745856967783240171520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (247382161048 : Int) * 428022448745856967783240171520000 ≤ (96301954133933757345517846367277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4283830199656450718839657725952 rfl
  have hInt80 : (96301954133933757345517846367277 : Int) * 1099511627776 < ((247382161048 : Int)+1) * 428022448745856967783240171520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423738618546200517064400513794047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P02AtanValue.lo))) = N3.frac (247382161048) 1099511627776 := root129_rdn_cert (247382161048 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (428022448745856967783240171520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((247382161589 : Int)-1) * 428022448745856967783240171520000 < (96301954344239993964862686784941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106314064217358626061847380361215 rfl
  have hInt84 : (96301954344239993964862686784941 : Int) * 1099511627776 ≤ (247382161589 : Int) * 428022448745856967783240171520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321708384528498341721392791158784 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P02AtanValue.hi))) = N3.frac (247382161589) 1099511627776 := root129_rup_cert (247382161589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082P02.g.lo = N3.frac (30922770131) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (247382161048 : Int) * 137438953472 = (30922770131 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P02AtanValue.lo))) = q11EdgeS004G029082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082P02.g.hi = N3.frac (247382161589) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (247382161589 : Int) * 1099511627776 = (247382161589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P02AtanValue.hi))) = q11EdgeS004G029082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082P02.l.lo = N3.frac (565312297513) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (565312297513 : Int) * 1099511627776 = (565312297513 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.lo) = q11EdgeS004G029082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082P02.l.hi = N3.frac (565312297897) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (565312297897 : Int) * 1099511627776 = (565312297897 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P02LogValue.hi) = q11EdgeS004G029082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082P02.a.lo = N3.frac (1093459072589) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1093459072589 : Int) * 1099511627776 = (1093459072589 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082P02AtanValue.lo = q11EdgeS004G029082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082P02.a.hi = N3.frac (1093459072591) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1093459072591 : Int) * 1099511627776 = (1093459072591 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G029082P02AtanValue.hi = q11EdgeS004G029082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082P02_exact : edge (q11EdgeS004G029082X - pinnedEdge 2) q11EdgeS004G029082Y = q11EdgeS004G029082P02 := by
  rw [q11EdgeS004G029082P02U_exact]
  exact q11EdgeS004G029082P02AtU_exact

end Li2Lean.P0.Q11Data
end
