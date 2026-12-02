/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G039.Coordinates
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
def q11EdgeS001G039082F02U : Rat := ((24575791762926722428189 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082F02LogArgument : Rat := ((604458195945313212108557040016944516261819721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082F02AtanArgument : Rat := ((24575791762926722428189 : Rat) / 699038747550000000000)
theorem q11EdgeS001G039082F02U_exact : q11EdgeS001G039082X + frequencyEdge 2 = q11EdgeS001G039082F02U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 2 + (5 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (24575791762926722428189 : Int) * 5018636378809567805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G039082X + frequencyEdge 2) = N3.frac (24575791762926722428189) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082F02U = N3.frac (24575791762926722428189) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24575791762926722428189 : Int) * 5018636378809567805000 = (24575791762926722428189 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X + frequencyEdge 2) = q11EdgeS001G039082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082F02LogArgument_exact : q11EdgeS001G039082F02U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082F02LogArgument := by
  have hBridge1 : q11EdgeS001G039082F02U = N3.frac (24575791762926722428189) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24575791762926722428189 : Int) * (24575791762926722428189 : Int) * (25186711102710811757916620610892518025000000 : Int) = (603969540774736939477554540016944516261819721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082F02U * q11EdgeS001G039082F02U) = N3.frac (603969540774736939477554540016944516261819721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02U ^ 2) = (q11EdgeS001G039082F02U * q11EdgeS001G039082F02U) := pow_two q11EdgeS001G039082F02U
  have hBridge8 : (q11EdgeS001G039082F02U ^ 2) = N3.frac (603969540774736939477554540016944516261819721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt10 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139807749510000000 : Int) * (139807749510000000 : Int) * (1007468444108432470316664824435700721 : Int) = (19546206823050905240100000000000000 : Int) * 1003727275761913561 * 1003727275761913561 := rfl
  have hBridge14 : (q11EdgeS001G039082Y * q11EdgeS001G039082Y) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G039082Y ^ 2) = (q11EdgeS001G039082Y * q11EdgeS001G039082Y) := pow_two q11EdgeS001G039082Y
  have hBridge16 : (q11EdgeS001G039082Y ^ 2) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := hBridge15.trans hBridge14
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((603969540774736939477554540016944516261819721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (604458195945313212108557040016944516261819721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082F02U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (604458195945313212108557040016944516261819721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082F02LogArgument = N3.frac (604458195945313212108557040016944516261819721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (604458195945313212108557040016944516261819721 : Int) * 25186711102710811757916620610892518025000000 = (604458195945313212108557040016944516261819721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082F02U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082F02AtanArgument_exact : q11EdgeS001G039082F02U / q11EdgeS001G039082Y = q11EdgeS001G039082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G039082F02U = N3.frac (24575791762926722428189) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24575791762926722428189 : Int) * 1003727275761913561 * (699038747550000000000 : Int) = (24575791762926722428189 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082F02U / q11EdgeS001G039082Y) = N3.frac (24575791762926722428189) (699038747550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082F02AtanArgument = N3.frac (24575791762926722428189) (699038747550000000000) := rfl
  have hInt10 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24575791762926722428189 : Int) * 699038747550000000000 = (24575791762926722428189 : Int) * 699038747550000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082F02U / q11EdgeS001G039082Y) = q11EdgeS001G039082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082F02LogK : Int := 5
def q11EdgeS001G039082F02LogDown : Rat := ((206150630211 : Rat) / 274877906944)
def q11EdgeS001G039082F02LogUp : Rat := ((824602520845 : Rat) / 1099511627776)
def q11EdgeS001G039082F02LogY : Rat := ((-68727276733 : Rat) / 481028537155)
theorem q11EdgeS001G039082F02LogK_exact : logRed q11EdgeS001G039082F02LogArgument = q11EdgeS001G039082F02LogK := by
  have hBridge1 : q11EdgeS001G039082F02LogArgument = N3.frac (604458195945313212108557040016944516261819721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3574060272741624877904973702684410399370681 : Int) * 604458195945313212108557040016944516261819721 + (-85774201159146140312555054614644304657338731 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082F02LogArgument.num = (604458195945313212108557040016944516261819721 : Int) ∧ q11EdgeS001G039082F02LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (3574060272741624877904973702684410399370681) (-85774201159146140312555054614644304657338731) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 604458195945313212108557040016944516261819721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (604458195945313212108557040016944516261819721 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 604458195945313212108557040016944516261819721 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402987377643372988126665929774280288400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (604458195945313212108557040016944516261819721 : Int) * 1 * (402987377643372988126665929774280288400000000 : Int) = (604458195945313212108557040016944516261819721 : Int) * 25186711102710811757916620610892518025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082F02LogArgument / pow2z (4 : Int)) = N3.frac (604458195945313212108557040016944516261819721) (402987377643372988126665929774280288400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (402987377643372988126665929774280288400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402987377643372988126665929774280288399999999 rfl
  have hInt41 : (4 : Int) * 402987377643372988126665929774280288400000000 < (604458195945313212108557040016944516261819721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201425077262447683819007400953712395185459162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G039082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G039082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 604458195945313212108557040016944516261819721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G039082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G039082F02LogDown_exact : rdn (q11EdgeS001G039082F02LogArgument / pow2z q11EdgeS001G039082F02LogK) = q11EdgeS001G039082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F02LogArgument = N3.frac (604458195945313212108557040016944516261819721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805974755286745976253331859548560576800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604458195945313212108557040016944516261819721 : Int) * 1 * (805974755286745976253331859548560576800000000 : Int) = (604458195945313212108557040016944516261819721 : Int) * 25186711102710811757916620610892518025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F02LogArgument / pow2z q11EdgeS001G039082F02LogK) = N3.frac (604458195945313212108557040016944516261819721) (805974755286745976253331859548560576800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805974755286745976253331859548560576800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824602520844 : Int) * 805974755286745976253331859548560576800000000 ≤ (604458195945313212108557040016944516261819721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298944843267490549733832235991641217368170496 rfl
  have hInt18 : (604458195945313212108557040016944516261819721 : Int) * 1099511627776 < ((824602520844 : Int)+1) * 805974755286745976253331859548560576800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507029912019255426519499623556919359431829503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082F02LogArgument / pow2z q11EdgeS001G039082F02LogK)) = N3.frac (824602520844) 1099511627776 := root129_rdn_cert (824602520844 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F02LogDown = N3.frac (206150630211) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824602520844 : Int) * 274877906944 = (206150630211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082F02LogArgument / pow2z q11EdgeS001G039082F02LogK)) = q11EdgeS001G039082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F02LogUp_exact : rup (q11EdgeS001G039082F02LogArgument / pow2z q11EdgeS001G039082F02LogK) = q11EdgeS001G039082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F02LogArgument = N3.frac (604458195945313212108557040016944516261819721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805974755286745976253331859548560576800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604458195945313212108557040016944516261819721 : Int) * 1 * (805974755286745976253331859548560576800000000 : Int) = (604458195945313212108557040016944516261819721 : Int) * 25186711102710811757916620610892518025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F02LogArgument / pow2z q11EdgeS001G039082F02LogK) = N3.frac (604458195945313212108557040016944516261819721) (805974755286745976253331859548560576800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805974755286745976253331859548560576800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824602520845 : Int)-1) * 805974755286745976253331859548560576800000000 < (604458195945313212108557040016944516261819721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298944843267490549733832235991641217368170495 rfl
  have hInt18 : (604458195945313212108557040016944516261819721 : Int) * 1099511627776 ≤ (824602520845 : Int) * 805974755286745976253331859548560576800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507029912019255426519499623556919359431829504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082F02LogArgument / pow2z q11EdgeS001G039082F02LogK)) = N3.frac (824602520845) 1099511627776 := root129_rup_cert (824602520845 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F02LogUp = N3.frac (824602520845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824602520845 : Int) * 1099511627776 = (824602520845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082F02LogArgument / pow2z q11EdgeS001G039082F02LogK)) = q11EdgeS001G039082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F02LogY_exact : logCoordinate q11EdgeS001G039082F02LogDown = q11EdgeS001G039082F02LogY := by
  have hBridge1 : q11EdgeS001G039082F02LogDown = N3.frac (206150630211) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206150630211 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68727276733 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082F02LogDown - (1 : Rat)) = N3.frac (-68727276733) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206150630211 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481028537155 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082F02LogDown + (1 : Rat)) = N3.frac (481028537155) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68727276733 : Int) * 274877906944 * (481028537155 : Int) = (-68727276733 : Int) * 274877906944 * (481028537155 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082F02LogDown - (1 : Rat)) / (q11EdgeS001G039082F02LogDown + (1 : Rat))) = N3.frac (-68727276733) (481028537155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082F02LogDown = ((q11EdgeS001G039082F02LogDown - (1 : Rat)) / (q11EdgeS001G039082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082F02LogDown = N3.frac (-68727276733) (481028537155) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt23 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68727276733 : Int) * 481028537155 = (-68727276733 : Int) * 481028537155 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082F02LogDown = q11EdgeS001G039082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082F02LogH0 : Rat := ((462831890877646084336622824879669827093416847310158563610528899545774201188785667544542376010810577511137699511138965212 : Rat) / 459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125)
def q11EdgeS001G039082F02LogH1 : Rat := ((670414695742588163438825570579714737903116189340382819887187561742350458051143586560899395986983 : Rat) / 1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125)
def q11EdgeS001G039082F02LogH2 : Rat := ((1742511944512139761486339102547962536447903812930755182351027276296322272 : Rat) / 8585355545267440001241918330139516192892256215436220640071076215627078125)
def q11EdgeS001G039082F02LogH3 : Rat := ((5386083696667261015865086734334750449105157029023 : Rat) / 37103647192727149060775752099277109591993815533125)
def q11EdgeS001G039082F02LogH4 : Rat := ((2587783936236480638813876 : Rat) / 22907456902190442333908475)
def q11EdgeS001G039082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F02LogP1 : Rat := ((4723438567134363153289 : Rat) / 231388453557479215494025)
def q11EdgeS001G039082F02LogP2 : Rat := ((22310871897492325689476044450687763311517521 : Rat) / 53540616439721715816415226694483563624810700625)
def q11EdgeS001G039082F02LogP3 : Rat := ((105384032787009480848970018032301093275210631730934385933332276569 : Rat) / 12388680440501356423148511298902620768964294683169149552772115751265625)
def q11EdgeS001G039082F02LogP4 : Rat := ((497775004826312809388246842163662904123033408915468858638990030272286446634211889985441 : Rat) / 2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625)
def q11EdgeS001G039082F02LogP5 : Rat := ((2351209655552099679547475393620304336090565743913213297820654000413231802653041757044822818188867213061265449 : Rat) / 663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625)
def q11EdgeS001G039082F02LogP6 : Rat := ((11105794366453489247566410040878496469833468803821685251859477551762322776850064489130720493598855908179543098332988615472306411761 : Rat) / 153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625)
theorem q11EdgeS001G039082F02LogH6_exact : hsum (q11EdgeS001G039082F02LogY ^ 2) 6 0 = q11EdgeS001G039082F02LogH6 := by
  have hBridge1 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt2 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge6 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge8 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082F02LogH5_exact : hsum (q11EdgeS001G039082F02LogY ^ 2) 5 1 = q11EdgeS001G039082F02LogH5 := by
  have hBridge1 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt2 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge6 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge8 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4723438567134363153289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231388453557479215494025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH6)) = q11EdgeS001G039082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 5 0 q11EdgeS001G039082F02LogH6 q11EdgeS001G039082F02LogH5 q11EdgeS001G039082F02LogH6_exact hBridge32
theorem q11EdgeS001G039082F02LogH4_exact : hsum (q11EdgeS001G039082F02LogY ^ 2) 4 2 = q11EdgeS001G039082F02LogH4 := by
  have hBridge1 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt2 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge6 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge8 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F02LogH4 = N3.frac (2587783936236480638813876) (22907456902190442333908475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2545272989132271370434275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4723438567134363153289 : Int) * (1 : Int) * (2545272989132271370434275 : Int) = (4723438567134363153289 : Int) * 231388453557479215494025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH5) = N3.frac (4723438567134363153289) (2545272989132271370434275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2545272989132271370434275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22907456902190442333908475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2545272989132271370434275 + (4723438567134363153289 : Int) * 9) * (22907456902190442333908475 : Int) = (2587783936236480638813876 : Int) * 9 * 2545272989132271370434275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH5)) = N3.frac (2587783936236480638813876) (22907456902190442333908475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22907456902190442333908475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22907456902190442333908475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2587783936236480638813876 : Int) * 22907456902190442333908475 = (2587783936236480638813876 : Int) * 22907456902190442333908475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH5)) = q11EdgeS001G039082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 4 1 q11EdgeS001G039082F02LogH5 q11EdgeS001G039082F02LogH4 q11EdgeS001G039082F02LogH5_exact hBridge32
theorem q11EdgeS001G039082F02LogH3_exact : hsum (q11EdgeS001G039082F02LogY ^ 2) 3 3 = q11EdgeS001G039082F02LogH3 := by
  have hBridge1 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt2 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge6 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge8 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F02LogH3 = N3.frac (5386083696667261015865086734334750449105157029023) (37103647192727149060775752099277109591993815533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F02LogH4 = N3.frac (2587783936236480638813876) (22907456902190442333908475) := rfl
  have hInt19 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22907456902190442333908475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5300521027532449865825107442753872798856259361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4723438567134363153289 : Int) * (2587783936236480638813876 : Int) * (5300521027532449865825107442753872798856259361875 : Int) = (12223238447830164291425613082982521464128238164 : Int) * 231388453557479215494025 * 22907456902190442333908475 := rfl
  have hBridge23 : ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH4) = N3.frac (12223238447830164291425613082982521464128238164) (5300521027532449865825107442753872798856259361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5300521027532449865825107442753872798856259361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37103647192727149060775752099277109591993815533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5300521027532449865825107442753872798856259361875 + (12223238447830164291425613082982521464128238164 : Int) * 7) * (37103647192727149060775752099277109591993815533125 : Int) = (5386083696667261015865086734334750449105157029023 : Int) * 7 * 5300521027532449865825107442753872798856259361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH4)) = N3.frac (5386083696667261015865086734334750449105157029023) (37103647192727149060775752099277109591993815533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37103647192727149060775752099277109591993815533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37103647192727149060775752099277109591993815533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5386083696667261015865086734334750449105157029023 : Int) * 37103647192727149060775752099277109591993815533125 = (5386083696667261015865086734334750449105157029023 : Int) * 37103647192727149060775752099277109591993815533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH4)) = q11EdgeS001G039082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 3 2 q11EdgeS001G039082F02LogH4 q11EdgeS001G039082F02LogH3 q11EdgeS001G039082F02LogH4_exact hBridge32
theorem q11EdgeS001G039082F02LogH2_exact : hsum (q11EdgeS001G039082F02LogY ^ 2) 2 4 = q11EdgeS001G039082F02LogH2 := by
  have hBridge1 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt2 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge6 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge8 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F02LogH2 = N3.frac (1742511944512139761486339102547962536447903812930755182351027276296322272) (8585355545267440001241918330139516192892256215436220640071076215627078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F02LogH3 = N3.frac (5386083696667261015865086734334750449105157029023) (37103647192727149060775752099277109591993815533125) := rfl
  have hInt19 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37103647192727149060775752099277109591993815533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8585355545267440001241918330139516192892256215436220640071076215627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4723438567134363153289 : Int) * (5386083696667261015865086734334750449105157029023 : Int) * (8585355545267440001241918330139516192892256215436220640071076215627078125 : Int) = (25440835458651761237955436520059297869452569843511054336812033170906647 : Int) * 231388453557479215494025 * 37103647192727149060775752099277109591993815533125 := rfl
  have hBridge23 : ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH3) = N3.frac (25440835458651761237955436520059297869452569843511054336812033170906647) (8585355545267440001241918330139516192892256215436220640071076215627078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8585355545267440001241918330139516192892256215436220640071076215627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8585355545267440001241918330139516192892256215436220640071076215627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8585355545267440001241918330139516192892256215436220640071076215627078125 + (25440835458651761237955436520059297869452569843511054336812033170906647 : Int) * 5) * (8585355545267440001241918330139516192892256215436220640071076215627078125 : Int) = (1742511944512139761486339102547962536447903812930755182351027276296322272 : Int) * 5 * 8585355545267440001241918330139516192892256215436220640071076215627078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH3)) = N3.frac (1742511944512139761486339102547962536447903812930755182351027276296322272) (8585355545267440001241918330139516192892256215436220640071076215627078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8585355545267440001241918330139516192892256215436220640071076215627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8585355545267440001241918330139516192892256215436220640071076215627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1742511944512139761486339102547962536447903812930755182351027276296322272 : Int) * 8585355545267440001241918330139516192892256215436220640071076215627078125 = (1742511944512139761486339102547962536447903812930755182351027276296322272 : Int) * 8585355545267440001241918330139516192892256215436220640071076215627078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH3)) = q11EdgeS001G039082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 2 3 q11EdgeS001G039082F02LogH3 q11EdgeS001G039082F02LogH2 q11EdgeS001G039082F02LogH3_exact hBridge32
theorem q11EdgeS001G039082F02LogH1_exact : hsum (q11EdgeS001G039082F02LogY ^ 2) 1 5 = q11EdgeS001G039082F02LogH1 := by
  have hBridge1 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt2 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge6 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge8 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F02LogH1 = N3.frac (670414695742588163438825570579714737903116189340382819887187561742350458051143586560899395986983) (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F02LogH2 = N3.frac (1742511944512139761486339102547962536447903812930755182351027276296322272) (8585355545267440001241918330139516192892256215436220640071076215627078125) := rfl
  have hInt19 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8585355545267440001241918330139516192892256215436220640071076215627078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4723438567134363153289 : Int) * (1742511944512139761486339102547962536447903812930755182351027276296322272 : Int) * (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 : Int) = (8230648122400934348607153457709195091244258637062861278331502607835775765157487129619680752608 : Int) * 231388453557479215494025 * 8585355545267440001241918330139516192892256215436220640071076215627078125 := rfl
  have hBridge23 : ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH2) = N3.frac (8230648122400934348607153457709195091244258637062861278331502607835775765157487129619680752608) (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 + (8230648122400934348607153457709195091244258637062861278331502607835775765157487129619680752608 : Int) * 3) * (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 : Int) = (670414695742588163438825570579714737903116189340382819887187561742350458051143586560899395986983 : Int) * 3 * 1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH2)) = N3.frac (670414695742588163438825570579714737903116189340382819887187561742350458051143586560899395986983) (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (670414695742588163438825570579714737903116189340382819887187561742350458051143586560899395986983 : Int) * 1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 = (670414695742588163438825570579714737903116189340382819887187561742350458051143586560899395986983 : Int) * 1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH2)) = q11EdgeS001G039082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 1 4 q11EdgeS001G039082F02LogH2 q11EdgeS001G039082F02LogH1 q11EdgeS001G039082F02LogH2_exact hBridge32
theorem q11EdgeS001G039082F02LogH0_exact : hsum (q11EdgeS001G039082F02LogY ^ 2) 0 6 = q11EdgeS001G039082F02LogH0 := by
  have hBridge1 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt2 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge6 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge8 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F02LogH0 = N3.frac (462831890877646084336622824879669827093416847310158563610528899545774201188785667544542376010810577511137699511138965212) (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F02LogH1 = N3.frac (670414695742588163438825570579714737903116189340382819887187561742350458051143586560899395986983) (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125) := rfl
  have hInt19 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4723438567134363153289 : Int) * (670414695742588163438825570579714737903116189340382819887187561742350458051143586560899395986983 : Int) * (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 : Int) = (3166662629844190668115907714351733046383810818135207360978475722922956130834368861734740271134751898050067508277637087 : Int) * 231388453557479215494025 * 1986552142860561687270655251366016628435615792109959875826568177403544046857958298293839145703125 := rfl
  have hBridge23 : ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH1) = N3.frac (3166662629844190668115907714351733046383810818135207360978475722922956130834368861734740271134751898050067508277637087) (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 + (3166662629844190668115907714351733046383810818135207360978475722922956130834368861734740271134751898050067508277637087 : Int) * 1) * (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 : Int) = (462831890877646084336622824879669827093416847310158563610528899545774201188785667544542376010810577511137699511138965212 : Int) * 1 * 459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH1)) = N3.frac (462831890877646084336622824879669827093416847310158563610528899545774201188785667544542376010810577511137699511138965212) (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (462831890877646084336622824879669827093416847310158563610528899545774201188785667544542376010810577511137699511138965212 : Int) * 459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 = (462831890877646084336622824879669827093416847310158563610528899545774201188785667544542376010810577511137699511138965212 : Int) * 459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F02LogY ^ 2) * q11EdgeS001G039082F02LogH1)) = q11EdgeS001G039082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 0 5 q11EdgeS001G039082F02LogH1 q11EdgeS001G039082F02LogH0 q11EdgeS001G039082F02LogH1_exact hBridge32
theorem q11EdgeS001G039082F02LogP0_exact : (q11EdgeS001G039082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F02LogP0 := by
  have hBridge1 : q11EdgeS001G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082F02LogP1_exact : (q11EdgeS001G039082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F02LogP1 := by
  have hBridge1 : q11EdgeS001G039082F02LogP1 = N3.frac (4723438567134363153289) (231388453557479215494025) := rfl
  have hBridge2 : q11EdgeS001G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt4 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge8 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge10 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4723438567134363153289 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 1 * 231388453557479215494025 := rfl
  have hBridge15 : (q11EdgeS001G039082F02LogP0 * (q11EdgeS001G039082F02LogY ^ 2)) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4723438567134363153289 : Int) * 231388453557479215494025 = (4723438567134363153289 : Int) * 231388453557479215494025 := rfl
  have hBridge19 : (q11EdgeS001G039082F02LogP0 * (q11EdgeS001G039082F02LogY ^ 2)) = q11EdgeS001G039082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 0 q11EdgeS001G039082F02LogP0 q11EdgeS001G039082F02LogP1 q11EdgeS001G039082F02LogP0_exact hBridge19
theorem q11EdgeS001G039082F02LogP2_exact : (q11EdgeS001G039082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F02LogP2 := by
  have hBridge1 : q11EdgeS001G039082F02LogP2 = N3.frac (22310871897492325689476044450687763311517521) (53540616439721715816415226694483563624810700625) := rfl
  have hBridge2 : q11EdgeS001G039082F02LogP1 = N3.frac (4723438567134363153289) (231388453557479215494025) := rfl
  have hBridge3 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt4 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge8 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge10 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge9.trans hBridge8
  have hInt11 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53540616439721715816415226694483563624810700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4723438567134363153289 : Int) * (4723438567134363153289 : Int) * (53540616439721715816415226694483563624810700625 : Int) = (22310871897492325689476044450687763311517521 : Int) * 231388453557479215494025 * 231388453557479215494025 := rfl
  have hBridge15 : (q11EdgeS001G039082F02LogP1 * (q11EdgeS001G039082F02LogY ^ 2)) = N3.frac (22310871897492325689476044450687763311517521) (53540616439721715816415226694483563624810700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53540616439721715816415226694483563624810700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53540616439721715816415226694483563624810700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22310871897492325689476044450687763311517521 : Int) * 53540616439721715816415226694483563624810700625 = (22310871897492325689476044450687763311517521 : Int) * 53540616439721715816415226694483563624810700625 := rfl
  have hBridge19 : (q11EdgeS001G039082F02LogP1 * (q11EdgeS001G039082F02LogY ^ 2)) = q11EdgeS001G039082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 1 q11EdgeS001G039082F02LogP1 q11EdgeS001G039082F02LogP2 q11EdgeS001G039082F02LogP1_exact hBridge19
theorem q11EdgeS001G039082F02LogP3_exact : (q11EdgeS001G039082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F02LogP3 := by
  have hBridge1 : q11EdgeS001G039082F02LogP3 = N3.frac (105384032787009480848970018032301093275210631730934385933332276569) (12388680440501356423148511298902620768964294683169149552772115751265625) := rfl
  have hBridge2 : q11EdgeS001G039082F02LogP2 = N3.frac (22310871897492325689476044450687763311517521) (53540616439721715816415226694483563624810700625) := rfl
  have hBridge3 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt4 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge8 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge10 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge9.trans hBridge8
  have hInt11 : (53540616439721715816415226694483563624810700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12388680440501356423148511298902620768964294683169149552772115751265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22310871897492325689476044450687763311517521 : Int) * (4723438567134363153289 : Int) * (12388680440501356423148511298902620768964294683169149552772115751265625 : Int) = (105384032787009480848970018032301093275210631730934385933332276569 : Int) * 53540616439721715816415226694483563624810700625 * 231388453557479215494025 := rfl
  have hBridge15 : (q11EdgeS001G039082F02LogP2 * (q11EdgeS001G039082F02LogY ^ 2)) = N3.frac (105384032787009480848970018032301093275210631730934385933332276569) (12388680440501356423148511298902620768964294683169149552772115751265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12388680440501356423148511298902620768964294683169149552772115751265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12388680440501356423148511298902620768964294683169149552772115751265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105384032787009480848970018032301093275210631730934385933332276569 : Int) * 12388680440501356423148511298902620768964294683169149552772115751265625 = (105384032787009480848970018032301093275210631730934385933332276569 : Int) * 12388680440501356423148511298902620768964294683169149552772115751265625 := rfl
  have hBridge19 : (q11EdgeS001G039082F02LogP2 * (q11EdgeS001G039082F02LogY ^ 2)) = q11EdgeS001G039082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 2 q11EdgeS001G039082F02LogP2 q11EdgeS001G039082F02LogP3 q11EdgeS001G039082F02LogP2_exact hBridge19
theorem q11EdgeS001G039082F02LogP4_exact : (q11EdgeS001G039082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F02LogP4 := by
  have hBridge1 : q11EdgeS001G039082F02LogP4 = N3.frac (497775004826312809388246842163662904123033408915468858638990030272286446634211889985441) (2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625) := rfl
  have hBridge2 : q11EdgeS001G039082F02LogP3 = N3.frac (105384032787009480848970018032301093275210631730934385933332276569) (12388680440501356423148511298902620768964294683169149552772115751265625) := rfl
  have hBridge3 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt4 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge8 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge10 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge9.trans hBridge8
  have hInt11 : (12388680440501356423148511298902620768964294683169149552772115751265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105384032787009480848970018032301093275210631730934385933332276569 : Int) * (4723438567134363153289 : Int) * (2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625 : Int) = (497775004826312809388246842163662904123033408915468858638990030272286446634211889985441 : Int) * 12388680440501356423148511298902620768964294683169149552772115751265625 * 231388453557479215494025 := rfl
  have hBridge15 : (q11EdgeS001G039082F02LogP3 * (q11EdgeS001G039082F02LogY ^ 2)) = N3.frac (497775004826312809388246842163662904123033408915468858638990030272286446634211889985441) (2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (497775004826312809388246842163662904123033408915468858638990030272286446634211889985441 : Int) * 2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625 = (497775004826312809388246842163662904123033408915468858638990030272286446634211889985441 : Int) * 2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625 := rfl
  have hBridge19 : (q11EdgeS001G039082F02LogP3 * (q11EdgeS001G039082F02LogY ^ 2)) = q11EdgeS001G039082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 3 q11EdgeS001G039082F02LogP3 q11EdgeS001G039082F02LogP4 q11EdgeS001G039082F02LogP3_exact hBridge19
theorem q11EdgeS001G039082F02LogP5_exact : (q11EdgeS001G039082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F02LogP5 := by
  have hBridge1 : q11EdgeS001G039082F02LogP5 = N3.frac (2351209655552099679547475393620304336090565743913213297820654000413231802653041757044822818188867213061265449) (663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625) := rfl
  have hBridge2 : q11EdgeS001G039082F02LogP4 = N3.frac (497775004826312809388246842163662904123033408915468858638990030272286446634211889985441) (2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625) := rfl
  have hBridge3 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt4 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge8 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge10 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge9.trans hBridge8
  have hInt11 : (2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (497775004826312809388246842163662904123033408915468858638990030272286446634211889985441 : Int) * (4723438567134363153289 : Int) * (663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625 : Int) = (2351209655552099679547475393620304336090565743913213297820654000413231802653041757044822818188867213061265449 : Int) * 2866597608745399260130815658536820531653125241139913240730978610971925031541065365503375390625 * 231388453557479215494025 := rfl
  have hBridge15 : (q11EdgeS001G039082F02LogP4 * (q11EdgeS001G039082F02LogY ^ 2)) = N3.frac (2351209655552099679547475393620304336090565743913213297820654000413231802653041757044822818188867213061265449) (663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2351209655552099679547475393620304336090565743913213297820654000413231802653041757044822818188867213061265449 : Int) * 663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625 = (2351209655552099679547475393620304336090565743913213297820654000413231802653041757044822818188867213061265449 : Int) * 663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625 := rfl
  have hBridge19 : (q11EdgeS001G039082F02LogP4 * (q11EdgeS001G039082F02LogY ^ 2)) = q11EdgeS001G039082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 4 q11EdgeS001G039082F02LogP4 q11EdgeS001G039082F02LogP5 q11EdgeS001G039082F02LogP4_exact hBridge19
theorem q11EdgeS001G039082F02LogP6_exact : (q11EdgeS001G039082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F02LogP6 := by
  have hBridge1 : q11EdgeS001G039082F02LogP6 = N3.frac (11105794366453489247566410040878496469833468803821685251859477551762322776850064489130720493598855908179543098332988615472306411761) (153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625) := rfl
  have hBridge2 : q11EdgeS001G039082F02LogP5 = N3.frac (2351209655552099679547475393620304336090565743913213297820654000413231802653041757044822818188867213061265449) (663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625) := rfl
  have hBridge3 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hInt4 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge8 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge10 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge9.trans hBridge8
  have hInt11 : (663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2351209655552099679547475393620304336090565743913213297820654000413231802653041757044822818188867213061265449 : Int) * (4723438567134363153289 : Int) * (153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625 : Int) = (11105794366453489247566410040878496469833468803821685251859477551762322776850064489130720493598855908179543098332988615472306411761 : Int) * 663297587659165791729447210916764926474795146453136156204257465833840180458804182803474221846574062933748386728515625 * 231388453557479215494025 := rfl
  have hBridge15 : (q11EdgeS001G039082F02LogP5 * (q11EdgeS001G039082F02LogY ^ 2)) = N3.frac (11105794366453489247566410040878496469833468803821685251859477551762322776850064489130720493598855908179543098332988615472306411761) (153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11105794366453489247566410040878496469833468803821685251859477551762322776850064489130720493598855908179543098332988615472306411761 : Int) * 153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625 = (11105794366453489247566410040878496469833468803821685251859477551762322776850064489130720493598855908179543098332988615472306411761 : Int) * 153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625 := rfl
  have hBridge19 : (q11EdgeS001G039082F02LogP5 * (q11EdgeS001G039082F02LogY ^ 2)) = q11EdgeS001G039082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02LogY ^ 2) 5 q11EdgeS001G039082F02LogP5 q11EdgeS001G039082F02LogP6 q11EdgeS001G039082F02LogP5_exact hBridge19
def q11EdgeS001G039082F02LogPositive : QI := ⟨((3494265539373 : Rat) / 1099511627776), ((3494265539421 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082F02LogPositive_exact : logPos q11EdgeS001G039082F02LogArgument q11EdgeS001G039082F02LogK = q11EdgeS001G039082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082F02LogArgument q11EdgeS001G039082F02LogK q11EdgeS001G039082F02LogDown q11EdgeS001G039082F02LogUp q11EdgeS001G039082F02LogY q11EdgeS001G039082F02LogH0 q11EdgeS001G039082F02LogP6 q11EdgeS001G039082F02LogPositive
    q11EdgeS001G039082F02LogDown_exact q11EdgeS001G039082F02LogUp_exact q11EdgeS001G039082F02LogY_exact q11EdgeS001G039082F02LogH0_exact q11EdgeS001G039082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F02LogDown = N3.frac (206150630211) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G039082F02LogUp = N3.frac (824602520845) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082F02LogY = N3.frac (-68727276733) (481028537155) := rfl
  have hBridge7 : q11EdgeS001G039082F02LogH0 = N3.frac (462831890877646084336622824879669827093416847310158563610528899545774201188785667544542376010810577511137699511138965212) (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125) := rfl
  have hBridge8 : q11EdgeS001G039082F02LogP6 = N3.frac (11105794366453489247566410040878496469833468803821685251859477551762322776850064489130720493598855908179543098332988615472306411761) (153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206150630211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206150630210 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481028537155 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481028537154 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68727276733 : Int) * 1 < (0 : Int) * 481028537155 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68727276732 rfl
  have hBridge16 : q11EdgeS001G039082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082F02LogY) = N3.frac (68727276733) (481028537155) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68727276733) (481028537155))
  have hInt18 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68727276733 : Int) * (462831890877646084336622824879669827093416847310158563610528899545774201188785667544542376010810577511137699511138965212 : Int) * (221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 : Int) = (-31809175445205640681836933612149265632319520707609674283370603311576381525833690149557900479940319160251507063971046478144384012396 : Int) * 481028537155 * 459665228247801893668506917165318094047033036492023356249550423822851245057951298682807635739675825613087632002861328125 := rfl
  have hBridge22 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0) = N3.frac (-31809175445205640681836933612149265632319520707609674283370603311576381525833690149557900479940319160251507063971046478144384012396) (221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31809175445205640681836933612149265632319520707609674283370603311576381525833690149557900479940319160251507063971046478144384012396 : Int) * (221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 : Int) = (-63618350890411281363673867224298531264639041415219348566741206623152763051667380299115800959880638320503014127942092956288768024792 : Int) * 1 * 221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) = N3.frac (-63618350890411281363673867224298531264639041415219348566741206623152763051667380299115800959880638320503014127942092956288768024792) (221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73827972735864425655978890164173477610203076119232281507668157966360391316729978908401036639109641545165504798612296809869174159960642236121571044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68727276733 : Int) * (11105794366453489247566410040878496469833468803821685251859477551762322776850064489130720493598855908179543098332988615472306411761 : Int) * (73827972735864425655978890164173477610203076119232281507668157966360391316729978908401036639109641545165504798612296809869174159960642236121571044921875 : Int) = (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813 : Int) * 481028537155 * 153479403056860882626108008550700051886619292353555920514684537908370055685350368885020494037615620649414992187777360536852480493789306640625 := rfl
  have hBridge32 : ((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) = N3.frac (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813) (73827972735864425655978890164173477610203076119232281507668157966360391316729978908401036639109641545165504798612296809869174159960642236121571044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481028537155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68727276733 : Int) * (-68727276733 : Int) * (231388453557479215494025 : Int) = (4723438567134363153289 : Int) * 481028537155 * 481028537155 := rfl
  have hBridge37 : (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) = N3.frac (4723438567134363153289) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082F02LogY ^ 2) = (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogY) := pow_two q11EdgeS001G039082F02LogY
  have hBridge39 : (q11EdgeS001G039082F02LogY ^ 2) = N3.frac (4723438567134363153289) (231388453557479215494025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231388453557479215494025 - (4723438567134363153289 : Int) * 1) * (231388453557479215494025 : Int) = (226665014990344852340736 : Int) * 1 * 231388453557479215494025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2)) = N3.frac (226665014990344852340736) (231388453557479215494025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (73827972735864425655978890164173477610203076119232281507668157966360391316729978908401036639109641545165504798612296809869174159960642236121571044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231388453557479215494025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (72320888486877471468442872683399152411204525842569254708295621317823521848315535881452030246768012372465469132144916345931563892548031427379200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (226665014990344852340736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813 : Int) * 231388453557479215494025 * (72320888486877471468442872683399152411204525842569254708295621317823521848315535881452030246768012372465469132144916345931563892548031427379200000000000 : Int) = (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813 : Int) * 73827972735864425655978890164173477610203076119232281507668157966360391316729978908401036639109641545165504798612296809869174159960642236121571044921875 * (226665014990344852340736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))) = N3.frac (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813) (72320888486877471468442872683399152411204525842569254708295621317823521848315535881452030246768012372465469132144916345931563892548031427379200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72320888486877471468442872683399152411204525842569254708295621317823521848315535881452030246768012372465469132144916345931563892548031427379200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36160444243438735734221436341699576205602262921284627354147810658911760924157767940726015123384006186232734566072458172965781946274015713689600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813 : Int) * (36160444243438735734221436341699576205602262921284627354147810658911760924157767940726015123384006186232734566072458172965781946274015713689600000000000 : Int) = (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813 : Int) * 1 * 72320888486877471468442872683399152411204525842569254708295621317823521848315535881452030246768012372465469132144916345931563892548031427379200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2)))) = N3.frac (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813) (36160444243438735734221436341699576205602262921284627354147810658911760924157767940726015123384006186232734566072458172965781946274015713689600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G039082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G039082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G039082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824602520845 : Int) * 274877906944 - (206150630211 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G039082F02LogUp - q11EdgeS001G039082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824602520844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206150630211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (824602520844 : Int) = (1 : Int) * 1099511627776 * (206150630211 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082F02LogUp - q11EdgeS001G039082F02LogDown) / q11EdgeS001G039082F02LogDown) = N3.frac (1) (824602520844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36160444243438735734221436341699576205602262921284627354147810658911760924157767940726015123384006186232734566072458172965781946274015713689600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (556870841348956530307010119662173473566274848987783261253876284147241118232029626287180632900113695267984112317515855863673041972619841990819840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-63618350890411281363673867224298531264639041415219348566741206623152763051667380299115800959880638320503014127942092956288768024792 : Int) * 36160444243438735734221436341699576205602262921284627354147810658911760924157767940726015123384006186232734566072458172965781946274015713689600000000000 - (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813 : Int) * 221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375) * (556870841348956530307010119662173473566274848987783261253876284147241118232029626287180632900113695267984112317515855863673041972619841990819840000000000 : Int) = (-160222827325488727606779362345868204994849845424750188298085864747100134194428000608793596832856418892371212550910699916816160460831517986486299595322997 : Int) * 221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 * 36160444243438735734221436341699576205602262921284627354147810658911760924157767940726015123384006186232734566072458172965781946274015713689600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))))) = N3.frac (-160222827325488727606779362345868204994849845424750188298085864747100134194428000608793596832856418892371212550910699916816160460831517986486299595322997) (556870841348956530307010119662173473566274848987783261253876284147241118232029626287180632900113695267984112317515855863673041972619841990819840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (556870841348956530307010119662173473566274848987783261253876284147241118232029626287180632900113695267984112317515855863673041972619841990819840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-160222827325488727606779362345868204994849845424750188298085864747100134194428000608793596832856418892371212550910699916816160460831517986486299595322997 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 556870841348956530307010119662173473566274848987783261253876284147241118232029626287180632900113695267984112317515855863673041972619841990819840000000000) * (5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 : Int) = (17282660554295707273827114660105760465463081384895274663195297116789744255915891647997720486818553816686149530215715459926743078787341423250260914582512948354611 : Int) * 556870841348956530307010119662173473566274848987783261253876284147241118232029626287180632900113695267984112317515855863673041972619841990819840000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))))) + ((q11EdgeS001G039082F02LogK : Rat) * L2.lo)) = N3.frac (17282660554295707273827114660105760465463081384895274663195297116789744255915891647997720486818553816686149530215715459926743078787341423250260914582512948354611) (5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36160444243438735734221436341699576205602262921284627354147810658911760924157767940726015123384006186232734566072458172965781946274015713689600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (309372689638309183503894510923429707536819360548768478474375713415133954573349792381767018277840941815546729065286586590929467762566578883788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-63618350890411281363673867224298531264639041415219348566741206623152763051667380299115800959880638320503014127942092956288768024792 : Int) * 36160444243438735734221436341699576205602262921284627354147810658911760924157767940726015123384006186232734566072458172965781946274015713689600000000000 + (763271002763041367290936609674806269311208396905575450290971116528770489327443388193383297975242925093647496768631539558503728258868492856813 : Int) * 221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375) * (309372689638309183503894510923429707536819360548768478474375713415133954573349792381767018277840941815546729065286586590929467762566578883788800000000000 : Int) = (-89012681834433322623154271240726309676036562405536094262996744932299013225189927520837966931389007397074294698903531675745727245794223975618416675185087 : Int) * 221112092325059328755600738857031722079697015311715727882814667497916397271396736406623435368120358788580424645159347442289208984375 * 36160444243438735734221436341699576205602262921284627354147810658911760924157767940726015123384006186232734566072458172965781946274015713689600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))))) = N3.frac (-89012681834433322623154271240726309676036562405536094262996744932299013225189927520837966931389007397074294698903531675745727245794223975618416675185087) (309372689638309183503894510923429707536819360548768478474375713415133954573349792381767018277840941815546729065286586590929467762566578883788800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (309372689638309183503894510923429707536819360548768478474375713415133954573349792381767018277840941815546729065286586590929467762566578883788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824602520844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2784354206744782651535050598310867367831374244938916306269381420736205591160148131435903164500568476339920561587579279318365209863099209954099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-89012681834433322623154271240726309676036562405536094262996744932299013225189927520837966931389007397074294698903531675745727245794223975618416675185087 : Int) * 824602520844 + (1 : Int) * 309372689638309183503894510923429707536819360548768478474375713415133954573349792381767018277840941815546729065286586590929467762566578883788800000000000) * (2784354206744782651535050598310867367831374244938916306269381420736205591160148131435903164500568476339920561587579279318365209863099209954099200000000000 : Int) = (-801114136506523301989592841457150058016864572170831569126605796668360365898415427422927328625674114706314886380838490496407538805131719247368950076665783 : Int) * 309372689638309183503894510923429707536819360548768478474375713415133954573349792381767018277840941815546729065286586590929467762566578883788800000000000 * 824602520844 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))))) + ((q11EdgeS001G039082F02LogUp - q11EdgeS001G039082F02LogDown) / q11EdgeS001G039082F02LogDown)) = N3.frac (-801114136506523301989592841457150058016864572170831569126605796668360365898415427422927328625674114706314886380838490496407538805131719247368950076665783) (2784354206744782651535050598310867367831374244938916306269381420736205591160148131435903164500568476339920561587579279318365209863099209954099200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2784354206744782651535050598310867367831374244938916306269381420736205591160148131435903164500568476339920561587579279318365209863099209954099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-801114136506523301989592841457150058016864572170831569126605796668360365898415427422927328625674114706314886380838490496407538805131719247368950076665783 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2784354206744782651535050598310867367831374244938916306269381420736205591160148131435903164500568476339920561587579279318365209863099209954099200000000000) * (5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 : Int) = (17282660554531879805190836811093875465883120267599324876482368207203484268816421887694442524893570848742244632161453451077861958293130030831617113702170561733069 : Int) * 2784354206744782651535050598310867367831374244938916306269381420736205591160148131435903164500568476339920561587579279318365209863099209954099200000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))))) + ((q11EdgeS001G039082F02LogUp - q11EdgeS001G039082F02LogDown) / q11EdgeS001G039082F02LogDown)) + ((q11EdgeS001G039082F02LogK : Rat) * L2.hi)) = N3.frac (17282660554531879805190836811093875465883120267599324876482368207203484268816421887694442524893570848742244632161453451077861958293130030831617113702170561733069) (5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494265539373 : Int) * 5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 ≤ (17282660554295707273827114660105760465463081384895274663195297116789744255915891647997720486818553816686149530215715459926743078787341423250260914582512948354611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1123310418727862619587568276203567937204147727336658308782386472965968412873371253674123497858846433180377493341557953485216531385287410212507309975361485275136 rfl
  have hInt115 : (17282660554295707273827114660105760465463081384895274663195297116789744255915891647997720486818553816686149530215715459926743078787341423250260914582512948354611 : Int) * 1099511627776 < ((3494265539373 : Int)+1) * 5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4314881391320540996691827423622344890591505094809662601899999114409433132361293065536624870306326372171029853509182826433465519128578234229092690024638514724863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))))) + ((q11EdgeS001G039082F02LogK : Rat) * L2.lo))) = N3.frac (3494265539373) 1099511627776 := root129_rdn_cert (3494265539373 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494265539421 : Int)-1) * 5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 < (17282660554531879805190836811093875465883120267599324876482368207203484268816421887694442524893570848742244632161453451077861958293130030831617113702170561733069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5202739742157448001586341326105540681951047565767093702952814766647338809298448906043176709017222264283275667527744506401998493567050965180427995514991798124543 rfl
  have hInt119 : (17282660554531879805190836811093875465883120267599324876482368207203484268816421887694442524893570848742244632161453451077861958293130030831617113702170561733069 : Int) * 1099511627776 ≤ (3494265539421 : Int) * 5438191810048403616279395699825912827795652822146320910682385587375401545234664319210748368165172805351407346850740779918682050513865644441600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235452067890955614693054373720372145844605256379227207729570820728062735936215413167571659147950541068131679322996273516683556946814679261172004485008201875456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))))) + ((q11EdgeS001G039082F02LogUp - q11EdgeS001G039082F02LogDown) / q11EdgeS001G039082F02LogDown)) + ((q11EdgeS001G039082F02LogK : Rat) * L2.hi))) = N3.frac (3494265539421) 1099511627776 := root129_rup_cert (3494265539421 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082F02LogPositive.lo = N3.frac (3494265539373) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G039082F02LogPositive.hi = N3.frac (3494265539421) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494265539373 : Int) * 1099511627776 = (3494265539373 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))))) + ((q11EdgeS001G039082F02LogK : Rat) * L2.lo))) = q11EdgeS001G039082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494265539421 : Int) * 1099511627776 = (3494265539421 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082F02LogY * q11EdgeS001G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F02LogY) * q11EdgeS001G039082F02LogP6) / ((1 : Rat) - (q11EdgeS001G039082F02LogY ^ 2))))) + ((q11EdgeS001G039082F02LogUp - q11EdgeS001G039082F02LogDown) / q11EdgeS001G039082F02LogDown)) + ((q11EdgeS001G039082F02LogK : Rat) * L2.hi))) = q11EdgeS001G039082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082F02LogValue : QI := ⟨((3494265539373 : Rat) / 1099511627776), ((3494265539421 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082F02LogValue_exact : logI q11EdgeS001G039082F02LogArgument = q11EdgeS001G039082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082F02LogArgument q11EdgeS001G039082F02LogK q11EdgeS001G039082F02LogPositive q11EdgeS001G039082F02LogValue q11EdgeS001G039082F02LogK_exact q11EdgeS001G039082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F02LogArgument = N3.frac (604458195945313212108557040016944516261819721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (604458195945313212108557040016944516261819721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604458195945313212108557040016944516261819720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F02LogPositive.lo = N3.frac (3494265539373) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082F02LogPositive.hi = N3.frac (3494265539421) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G039082F02LogValue.lo = N3.frac (3494265539373) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082F02LogValue.hi = N3.frac (3494265539421) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3494265539373 : Int) * 1099511627776 = (3494265539373 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082F02LogPositive.lo = q11EdgeS001G039082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3494265539421 : Int) * 1099511627776 = (3494265539421 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G039082F02LogPositive.hi = q11EdgeS001G039082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082F02AtanMagnitude : Rat := ((24575791762926722428189 : Rat) / 699038747550000000000)
def q11EdgeS001G039082F02AtanReduced : Rat := ((699038747550000000000 : Rat) / 24575791762926722428189)
def q11EdgeS001G039082F02AtanRatio : Rat := ((699038747550000000000 : Rat) / 24575791762926722428189)
def q11EdgeS001G039082F02AtanDown : Rat := ((7818682289 : Rat) / 274877906944)
def q11EdgeS001G039082F02AtanUp : Rat := ((31274729157 : Rat) / 1099511627776)
def q11EdgeS001G039082F02AtanIndex : Nat := 0
theorem q11EdgeS001G039082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082F02AtanArgument = q11EdgeS001G039082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082F02AtanArgument = N3.frac (24575791762926722428189) (699038747550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (0 : Int) * 699038747550000000000 ≤ (24575791762926722428189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24575791762926722428189 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082F02AtanMagnitude = N3.frac (24575791762926722428189) (699038747550000000000) := rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24575791762926722428189 : Int) * 699038747550000000000 = (24575791762926722428189 : Int) * 699038747550000000000 := rfl
  have hBridge11 : q11EdgeS001G039082F02AtanArgument = q11EdgeS001G039082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082F02AtanMagnitude = q11EdgeS001G039082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G039082F02AtanMagnitude = N3.frac (24575791762926722428189) (699038747550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (1 : Int) * 699038747550000000000 < (24575791762926722428189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23876753015376722428188 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 699038747550000000000 * (24575791762926722428189 : Int) = (699038747550000000000 : Int) * 1 * (24575791762926722428189 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082F02AtanMagnitude) = N3.frac (699038747550000000000) (24575791762926722428189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082F02AtanReduced = N3.frac (699038747550000000000) (24575791762926722428189) := rfl
  have hInt14 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (699038747550000000000 : Int) * 24575791762926722428189 = (699038747550000000000 : Int) * 24575791762926722428189 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082F02AtanMagnitude) = q11EdgeS001G039082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082F02AtanIndex_exact : atIdx q11EdgeS001G039082F02AtanReduced = q11EdgeS001G039082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G039082F02AtanReduced = N3.frac (699038747550000000000) (24575791762926722428189) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24575791762926722428189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24575791762926722428188 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (699038747550000000000 : Int) * 8 < (1 : Int) * 24575791762926722428189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18983481782526722428188 rfl
  have hBridge13 : q11EdgeS001G039082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082F02AtanIndex]
theorem q11EdgeS001G039082F02AtanRatio_exact : (q11EdgeS001G039082F02AtanReduced - (q11EdgeS001G039082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082F02AtanReduced * ((q11EdgeS001G039082F02AtanIndex : Rat) / 4)) = q11EdgeS001G039082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G039082F02AtanReduced = N3.frac (699038747550000000000) (24575791762926722428189) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((699038747550000000000 : Int) * 1 - (0 : Int) * 24575791762926722428189) * (24575791762926722428189 : Int) = (699038747550000000000 : Int) * 24575791762926722428189 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082F02AtanReduced - ((q11EdgeS001G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (699038747550000000000) (24575791762926722428189) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (699038747550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24575791762926722428189 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082F02AtanReduced * ((q11EdgeS001G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082F02AtanReduced * ((q11EdgeS001G039082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (699038747550000000000 : Int) * 1 * (24575791762926722428189 : Int) = (699038747550000000000 : Int) * 24575791762926722428189 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F02AtanReduced - ((q11EdgeS001G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F02AtanReduced * ((q11EdgeS001G039082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (699038747550000000000) (24575791762926722428189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082F02AtanRatio = N3.frac (699038747550000000000) (24575791762926722428189) := rfl
  have hInt35 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24575791762926722428189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (699038747550000000000 : Int) * 24575791762926722428189 = (699038747550000000000 : Int) * 24575791762926722428189 := rfl
  have hBridge38 : ((q11EdgeS001G039082F02AtanReduced - ((q11EdgeS001G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F02AtanReduced * ((q11EdgeS001G039082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082F02AtanDown_exact : rdn q11EdgeS001G039082F02AtanRatio = q11EdgeS001G039082F02AtanDown := by
  have hBridge1 : q11EdgeS001G039082F02AtanRatio = N3.frac (699038747550000000000) (24575791762926722428189) := rfl
  have hInt2 : 0 < (24575791762926722428189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31274729156 : Int) * 24575791762926722428189 ≤ (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17407826132398365421516 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 < ((31274729156 : Int)+1) * 24575791762926722428189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7167965630528357006672 rfl
  have hBridge5 : (rdn q11EdgeS001G039082F02AtanRatio) = N3.frac (31274729156) 1099511627776 := root129_rdn_cert (31274729156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31274729156 : Int) * 274877906944 = (7818682289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082F02AtanRatio) = q11EdgeS001G039082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082F02AtanUp_exact : rup q11EdgeS001G039082F02AtanRatio = q11EdgeS001G039082F02AtanUp := by
  have hBridge1 : q11EdgeS001G039082F02AtanRatio = N3.frac (699038747550000000000) (24575791762926722428189) := rfl
  have hInt2 : 0 < (24575791762926722428189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31274729157 : Int)-1) * 24575791762926722428189 < (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17407826132398365421515 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 ≤ (31274729157 : Int) * 24575791762926722428189 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7167965630528357006673 rfl
  have hBridge5 : (rup q11EdgeS001G039082F02AtanRatio) = N3.frac (31274729157) 1099511627776 := root129_rup_cert (31274729157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F02AtanUp = N3.frac (31274729157) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31274729157 : Int) * 1099511627776 = (31274729157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082F02AtanRatio) = q11EdgeS001G039082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082F02AtanH0 : Rat := ((775517892020137487847394506185988761557126460994695668008906730889067604101728442211433039906785148759466025052413583 : Rat) / (315 * 2 ^ 380))
def q11EdgeS001G039082F02AtanH1 : Rat := ((3420560104964484447356877229515330833881630542952728823163000322341330545829008406106668000017 : Rat) / (315 * 2 ^ 304))
def q11EdgeS001G039082F02AtanH2 : Rat := ((27159931078966492760651708134498440642801508778223914041252193971681103 : Rat) / (315 * 2 ^ 228))
def q11EdgeS001G039082F02AtanH3 : Rat := ((51348605427128788833815848148378812248727893725 : Rat) / (63 * 2 ^ 152))
def q11EdgeS001G039082F02AtanH4 : Rat := ((75507846804584605190437 : Rat) / (9 * 2 ^ 76))
def q11EdgeS001G039082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F02AtanP1 : Rat := ((61131792736322279521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G039082F02AtanP2 : Rat := ((3737096083156665415457762583001655989441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G039082F02AtanP3 : Rat := ((228455383191255080330273979084404224412261712935059826537761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G039082F02AtanP4 : Rat := ((13965887134744890309922088454159455316591300264148367755037868514507028703492481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G039082F02AtanP5 : Rat := ((853759717700094458077337561394213691722838769485712016755577507293089337518821454588112823803781601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G039082F02AtanP6 : Rat := ((52191862109063194291675522525462665522335413694485906465076608032928597279460932499176322501025644218491690468358893121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G039082F02AtanH6_exact : hsum (-q11EdgeS001G039082F02AtanDown ^ 2) 6 0 = q11EdgeS001G039082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge8 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (-61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082F02AtanH5_exact : hsum (-q11EdgeS001G039082F02AtanDown ^ 2) 5 1 = q11EdgeS001G039082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge8 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (-61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-61131792736322279521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH6)) = q11EdgeS001G039082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F02AtanDown ^ 2) 5 0 q11EdgeS001G039082F02AtanH6 q11EdgeS001G039082F02AtanH5 q11EdgeS001G039082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eba88e72951ff6d7 : q11EdgeS001G039082F02AtanH4 = N3.frac (75507846804584605190437) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanH4_exact : hsum (-q11EdgeS001G039082F02AtanDown ^ 2) 4 2 = q11EdgeS001G039082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge8 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (-61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F02AtanH4 = N3.frac (75507846804584605190437) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eba88e72951ff6d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-61131792736322279521 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-5557435703302025411 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH5) = N3.frac (-5557435703302025411) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-5557435703302025411 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75507846804584605190437 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH5)) = N3.frac (75507846804584605190437) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75507846804584605190437 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75507846804584605190437 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH5)) = q11EdgeS001G039082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F02AtanDown ^ 2) 4 1 q11EdgeS001G039082F02AtanH5 q11EdgeS001G039082F02AtanH4 q11EdgeS001G039082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd54c0d8a70ea362 : q11EdgeS001G039082F02AtanH3 = N3.frac (51348605427128788833815848148378812248727893725) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanH3_exact : hsum (-q11EdgeS001G039082F02AtanDown ^ 2) 3 3 = q11EdgeS001G039082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge8 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (-61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F02AtanH3 = N3.frac (51348605427128788833815848148378812248727893725) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd54c0d8a70ea362
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F02AtanH4 = N3.frac (75507846804584605190437) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eba88e72951ff6d7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-61131792736322279521 : Int) * (75507846804584605190437 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-4615930040823840611778107400430380150140677 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH4) = N3.frac (-4615930040823840611778107400430380150140677) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-4615930040823840611778107400430380150140677 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51348605427128788833815848148378812248727893725 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH4)) = N3.frac (51348605427128788833815848148378812248727893725) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51348605427128788833815848148378812248727893725 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51348605427128788833815848148378812248727893725 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH4)) = q11EdgeS001G039082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F02AtanDown ^ 2) 3 2 q11EdgeS001G039082F02AtanH4 q11EdgeS001G039082F02AtanH3 q11EdgeS001G039082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_149e3f7973cbd695 : q11EdgeS001G039082F02AtanH2 = N3.frac (27159931078966492760651708134498440642801508778223914041252193971681103) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanH2_exact : hsum (-q11EdgeS001G039082F02AtanDown ^ 2) 2 4 = q11EdgeS001G039082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge8 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (-61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F02AtanH2 = N3.frac (27159931078966492760651708134498440642801508778223914041252193971681103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_149e3f7973cbd695
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F02AtanH3 = N3.frac (51348605427128788833815848148378812248727893725) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd54c0d8a70ea362
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-61131792736322279521 : Int) * (51348605427128788833815848148378812248727893725 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-3139032304270430474528614643469415244946559939396603940049031905725 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH3) = N3.frac (-3139032304270430474528614643469415244946559939396603940049031905725) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-3139032304270430474528614643469415244946559939396603940049031905725 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27159931078966492760651708134498440642801508778223914041252193971681103 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH3)) = N3.frac (27159931078966492760651708134498440642801508778223914041252193971681103) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27159931078966492760651708134498440642801508778223914041252193971681103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27159931078966492760651708134498440642801508778223914041252193971681103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH3)) = q11EdgeS001G039082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F02AtanDown ^ 2) 2 3 q11EdgeS001G039082F02AtanH3 q11EdgeS001G039082F02AtanH2 q11EdgeS001G039082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_716a7acecf28100f : q11EdgeS001G039082F02AtanH1 = N3.frac (3420560104964484447356877229515330833881630542952728823163000322341330545829008406106668000017) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanH1_exact : hsum (-q11EdgeS001G039082F02AtanDown ^ 2) 1 5 = q11EdgeS001G039082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge8 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (-61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F02AtanH1 = N3.frac (3420560104964484447356877229515330833881630542952728823163000322341330545829008406106668000017) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_716a7acecf28100f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F02AtanH2 = N3.frac (27159931078966492760651708134498440642801508778223914041252193971681103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_149e3f7973cbd695
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-61131792736322279521 : Int) * (27159931078966492760651708134498440642801508778223914041252193971681103 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-1660335277452177574111527012424476684836358406044077905715632574030037773397260281439591663 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH2) = N3.frac (-1660335277452177574111527012424476684836358406044077905715632574030037773397260281439591663) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-1660335277452177574111527012424476684836358406044077905715632574030037773397260281439591663 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3420560104964484447356877229515330833881630542952728823163000322341330545829008406106668000017 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH2)) = N3.frac (3420560104964484447356877229515330833881630542952728823163000322341330545829008406106668000017) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3420560104964484447356877229515330833881630542952728823163000322341330545829008406106668000017 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3420560104964484447356877229515330833881630542952728823163000322341330545829008406106668000017 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH2)) = q11EdgeS001G039082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F02AtanDown ^ 2) 1 4 q11EdgeS001G039082F02AtanH2 q11EdgeS001G039082F02AtanH1 q11EdgeS001G039082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_53478ee65200f902 : q11EdgeS001G039082F02AtanH0 = N3.frac (775517892020137487847394506185988761557126460994695668008906730889067604101728442211433039906785148759466025052413583) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanH0_exact : hsum (-q11EdgeS001G039082F02AtanDown ^ 2) 0 6 = q11EdgeS001G039082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge8 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (-61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F02AtanH0 = N3.frac (775517892020137487847394506185988761557126460994695668008906730889067604101728442211433039906785148759466025052413583) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_53478ee65200f902
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F02AtanH1 = N3.frac (3420560104964484447356877229515330833881630542952728823163000322341330545829008406106668000017) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_716a7acecf28100f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-61131792736322279521 : Int) * (3420560104964484447356877229515330833881630542952728823163000322341330545829008406106668000017 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-209104971378821644349095785588635230380905892592813266325295507020043274622891700785326986261627918914463506751857 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH1) = N3.frac (-209104971378821644349095785588635230380905892592813266325295507020043274622891700785326986261627918914463506751857) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-209104971378821644349095785588635230380905892592813266325295507020043274622891700785326986261627918914463506751857 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (775517892020137487847394506185988761557126460994695668008906730889067604101728442211433039906785148759466025052413583 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH1)) = N3.frac (775517892020137487847394506185988761557126460994695668008906730889067604101728442211433039906785148759466025052413583) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (775517892020137487847394506185988761557126460994695668008906730889067604101728442211433039906785148759466025052413583 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (775517892020137487847394506185988761557126460994695668008906730889067604101728442211433039906785148759466025052413583 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F02AtanDown ^ 2)) * q11EdgeS001G039082F02AtanH1)) = q11EdgeS001G039082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F02AtanDown ^ 2) 0 5 q11EdgeS001G039082F02AtanH1 q11EdgeS001G039082F02AtanH0 q11EdgeS001G039082F02AtanH1_exact hBridge33
theorem q11EdgeS001G039082F02AtanP0_exact : (q11EdgeS001G039082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3f135735631766d : q11EdgeS001G039082F02AtanP1 = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanP1_exact : (q11EdgeS001G039082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G039082F02AtanP1 = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3f135735631766d
  have hBridge2 : q11EdgeS001G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge10 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (61131792736322279521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F02AtanP0 * (q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61131792736322279521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (61131792736322279521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F02AtanP0 * (q11EdgeS001G039082F02AtanDown ^ 2)) = q11EdgeS001G039082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02AtanDown ^ 2) 0 q11EdgeS001G039082F02AtanP0 q11EdgeS001G039082F02AtanP1 q11EdgeS001G039082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f77762e38f8cabbe : q11EdgeS001G039082F02AtanP2 = N3.frac (3737096083156665415457762583001655989441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanP2_exact : (q11EdgeS001G039082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G039082F02AtanP2 = N3.frac (3737096083156665415457762583001655989441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f77762e38f8cabbe
  have hBridge2 : q11EdgeS001G039082F02AtanP1 = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3f135735631766d
  have hBridge3 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge10 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61131792736322279521 : Int) * (61131792736322279521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (3737096083156665415457762583001655989441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F02AtanP1 * (q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (3737096083156665415457762583001655989441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3737096083156665415457762583001655989441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (3737096083156665415457762583001655989441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F02AtanP1 * (q11EdgeS001G039082F02AtanDown ^ 2)) = q11EdgeS001G039082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02AtanDown ^ 2) 1 q11EdgeS001G039082F02AtanP1 q11EdgeS001G039082F02AtanP2 q11EdgeS001G039082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_50b529ae34a642fb : q11EdgeS001G039082F02AtanP3 = N3.frac (228455383191255080330273979084404224412261712935059826537761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanP3_exact : (q11EdgeS001G039082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G039082F02AtanP3 = N3.frac (228455383191255080330273979084404224412261712935059826537761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_50b529ae34a642fb
  have hBridge2 : q11EdgeS001G039082F02AtanP2 = N3.frac (3737096083156665415457762583001655989441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f77762e38f8cabbe
  have hBridge3 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge10 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3737096083156665415457762583001655989441 : Int) * (61131792736322279521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (228455383191255080330273979084404224412261712935059826537761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F02AtanP2 * (q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (228455383191255080330273979084404224412261712935059826537761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228455383191255080330273979084404224412261712935059826537761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (228455383191255080330273979084404224412261712935059826537761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F02AtanP2 * (q11EdgeS001G039082F02AtanDown ^ 2)) = q11EdgeS001G039082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02AtanDown ^ 2) 2 q11EdgeS001G039082F02AtanP2 q11EdgeS001G039082F02AtanP3 q11EdgeS001G039082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80927be4db8ff1c8 : q11EdgeS001G039082F02AtanP4 = N3.frac (13965887134744890309922088454159455316591300264148367755037868514507028703492481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanP4_exact : (q11EdgeS001G039082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G039082F02AtanP4 = N3.frac (13965887134744890309922088454159455316591300264148367755037868514507028703492481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_80927be4db8ff1c8
  have hBridge2 : q11EdgeS001G039082F02AtanP3 = N3.frac (228455383191255080330273979084404224412261712935059826537761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_50b529ae34a642fb
  have hBridge3 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge10 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228455383191255080330273979084404224412261712935059826537761 : Int) * (61131792736322279521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (13965887134744890309922088454159455316591300264148367755037868514507028703492481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F02AtanP3 * (q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (13965887134744890309922088454159455316591300264148367755037868514507028703492481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13965887134744890309922088454159455316591300264148367755037868514507028703492481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (13965887134744890309922088454159455316591300264148367755037868514507028703492481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F02AtanP3 * (q11EdgeS001G039082F02AtanDown ^ 2)) = q11EdgeS001G039082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02AtanDown ^ 2) 3 q11EdgeS001G039082F02AtanP3 q11EdgeS001G039082F02AtanP4 q11EdgeS001G039082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6a81e00449490e97 : q11EdgeS001G039082F02AtanP5 = N3.frac (853759717700094458077337561394213691722838769485712016755577507293089337518821454588112823803781601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanP5_exact : (q11EdgeS001G039082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G039082F02AtanP5 = N3.frac (853759717700094458077337561394213691722838769485712016755577507293089337518821454588112823803781601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a81e00449490e97
  have hBridge2 : q11EdgeS001G039082F02AtanP4 = N3.frac (13965887134744890309922088454159455316591300264148367755037868514507028703492481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_80927be4db8ff1c8
  have hBridge3 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge10 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13965887134744890309922088454159455316591300264148367755037868514507028703492481 : Int) * (61131792736322279521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (853759717700094458077337561394213691722838769485712016755577507293089337518821454588112823803781601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F02AtanP4 * (q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (853759717700094458077337561394213691722838769485712016755577507293089337518821454588112823803781601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (853759717700094458077337561394213691722838769485712016755577507293089337518821454588112823803781601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (853759717700094458077337561394213691722838769485712016755577507293089337518821454588112823803781601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F02AtanP4 * (q11EdgeS001G039082F02AtanDown ^ 2)) = q11EdgeS001G039082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02AtanDown ^ 2) 4 q11EdgeS001G039082F02AtanP4 q11EdgeS001G039082F02AtanP5 q11EdgeS001G039082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e18b42d538e9ec7d : q11EdgeS001G039082F02AtanP6 = N3.frac (52191862109063194291675522525462665522335413694485906465076608032928597279460932499176322501025644218491690468358893121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanP6_exact : (q11EdgeS001G039082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G039082F02AtanP6 = N3.frac (52191862109063194291675522525462665522335413694485906465076608032928597279460932499176322501025644218491690468358893121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e18b42d538e9ec7d
  have hBridge2 : q11EdgeS001G039082F02AtanP5 = N3.frac (853759717700094458077337561394213691722838769485712016755577507293089337518821454588112823803781601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a81e00449490e97
  have hBridge3 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7818682289 : Int) * (7818682289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (61131792736322279521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F02AtanDown ^ 2) = (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanDown) := pow_two q11EdgeS001G039082F02AtanDown
  have hBridge10 : (q11EdgeS001G039082F02AtanDown ^ 2) = N3.frac (61131792736322279521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (853759717700094458077337561394213691722838769485712016755577507293089337518821454588112823803781601 : Int) * (61131792736322279521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (52191862109063194291675522525462665522335413694485906465076608032928597279460932499176322501025644218491690468358893121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F02AtanP5 * (q11EdgeS001G039082F02AtanDown ^ 2)) = N3.frac (52191862109063194291675522525462665522335413694485906465076608032928597279460932499176322501025644218491690468358893121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52191862109063194291675522525462665522335413694485906465076608032928597279460932499176322501025644218491690468358893121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (52191862109063194291675522525462665522335413694485906465076608032928597279460932499176322501025644218491690468358893121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F02AtanP5 * (q11EdgeS001G039082F02AtanDown ^ 2)) = q11EdgeS001G039082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F02AtanDown ^ 2) 5 q11EdgeS001G039082F02AtanP5 q11EdgeS001G039082F02AtanP6 q11EdgeS001G039082F02AtanP5_exact hBridge19
def q11EdgeS001G039082F02AtanSeries : QI := ⟨((5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Rat) / (4095 * 2 ^ 494)), ((5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS001G039082F02AtanShifted : QI := ⟨((5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Rat) / (4095 * 2 ^ 494)), ((5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS001G039082F02AtanPositive : QI := ⟨((6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233 : Rat) / (78105926513671875 * 2 ^ 494)), ((6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS001G039082F02AtanValue : QI := ⟨((1695842527437 : Rat) / 1099511627776), ((1695842527439 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_37f4f5a953666172 : q11EdgeS001G039082F02AtanSeries.lo = N3.frac (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_983ea6291e3ab676 : q11EdgeS001G039082F02AtanSeries.hi = N3.frac (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanSeries_exact : atser q11EdgeS001G039082F02AtanRatio = q11EdgeS001G039082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082F02AtanRatio q11EdgeS001G039082F02AtanDown q11EdgeS001G039082F02AtanUp q11EdgeS001G039082F02AtanH0 q11EdgeS001G039082F02AtanP6 q11EdgeS001G039082F02AtanSeries
    q11EdgeS001G039082F02AtanDown_exact q11EdgeS001G039082F02AtanUp_exact q11EdgeS001G039082F02AtanH0_exact q11EdgeS001G039082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F02AtanDown = N3.frac (7818682289) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G039082F02AtanUp = N3.frac (31274729157) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082F02AtanH0 = N3.frac (775517892020137487847394506185988761557126460994695668008906730889067604101728442211433039906785148759466025052413583) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_53478ee65200f902
  have hBridge7 : q11EdgeS001G039082F02AtanP6 = N3.frac (52191862109063194291675522525462665522335413694485906465076608032928597279460932499176322501025644218491690468358893121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e18b42d538e9ec7d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7818682289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7818682289 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (7818682289 : Int) * (775517892020137487847394506185988761557126460994695668008906730889067604101728442211433039906785148759466025052413583 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (6063528007140463407577376160312291269939748722312476342406262951055242099913847925406091502428611253533867331174536378105131487 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanH0) = N3.frac (6063528007140463407577376160312291269939748722312476342406262951055242099913847925406091502428611253533867331174536378105131487) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7818682289 : Int) * (52191862109063194291675522525462665522335413694485906465076608032928597279460932499176322501025644218491690468358893121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (408071587902062583590089308104655494450214832970565013838605072255253952350534776398734419826921388785936226558627792540806633969 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanP6) = N3.frac (408071587902062583590089308104655494450214832970565013838605072255253952350534776398734419826921388785936226558627792540806633969) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (408071587902062583590089308104655494450214832970565013838605072255253952350534776398734419826921388785936226558627792540806633969 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (408071587902062583590089308104655494450214832970565013838605072255253952350534776398734419826921388785936226558627792540806633969 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanP6) / (13 : Rat)) = N3.frac (408071587902062583590089308104655494450214832970565013838605072255253952350534776398734419826921388785936226558627792540806633969) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((6063528007140463407577376160312291269939748722312476342406262951055242099913847925406091502428611253533867331174536378105131487 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (408071587902062583590089308104655494450214832970565013838605072255253952350534776398734419826921388785936226558627792540806633969 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanH0) - ((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanP6) / (13 : Rat))) = N3.frac (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((6063528007140463407577376160312291269939748722312476342406262951055242099913847925406091502428611253533867331174536378105131487 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (408071587902062583590089308104655494450214832970565013838605072255253952350534776398734419826921388785936226558627792540806633969 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (5955913897203191827782291655695779178964762072481892136910929382901996312820272657895224811880869450056449024658058350510726366871464740256143084858251 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanH0) + ((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanP6) / (13 : Rat))) = N3.frac (5955913897203191827782291655695779178964762072481892136910929382901996312820272657895224811880869450056449024658058350510726366871464740256143084858251) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31274729157 : Int) * 274877906944 - (7818682289 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G039082F02AtanUp - q11EdgeS001G039082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((5955913897203191827782291655695779178964762072481892136910929382901996312820272657895224811880869450056449024658058350510726366871464740256143084858251 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanH0) + ((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F02AtanUp - q11EdgeS001G039082F02AtanDown)) = N3.frac (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082F02AtanSeries.lo = N3.frac (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_37f4f5a953666172
  have hBridge52 : q11EdgeS001G039082F02AtanSeries.hi = N3.frac (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_983ea6291e3ab676
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanH0) - ((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanP6) / (13 : Rat))) = q11EdgeS001G039082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanH0) + ((q11EdgeS001G039082F02AtanDown * q11EdgeS001G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F02AtanUp - q11EdgeS001G039082F02AtanDown)) = q11EdgeS001G039082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7179613ad977927c : q11EdgeS001G039082F02AtanShifted.lo = N3.frac (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57f226a764c0e92a : q11EdgeS001G039082F02AtanShifted.hi = N3.frac (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanShifted_exact : atanS q11EdgeS001G039082F02AtanReduced = q11EdgeS001G039082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082F02AtanReduced q11EdgeS001G039082F02AtanRatio q11EdgeS001G039082F02AtanIndex q11EdgeS001G039082F02AtanSeries q11EdgeS001G039082F02AtanShifted
    q11EdgeS001G039082F02AtanIndex_exact q11EdgeS001G039082F02AtanRatio_exact q11EdgeS001G039082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F02AtanSeries.lo = N3.frac (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_37f4f5a953666172
  have hBridge5 : q11EdgeS001G039082F02AtanSeries.hi = N3.frac (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_983ea6291e3ab676
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082F02AtanSeries.lo) = N3.frac (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082F02AtanSeries.hi) = N3.frac (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082F02AtanShifted.lo = N3.frac (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7179613ad977927c
  have hBridge17 : q11EdgeS001G039082F02AtanShifted.hi = N3.frac (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57f226a764c0e92a
  have hInt18 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082F02AtanSeries.lo) = q11EdgeS001G039082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082F02AtanSeries.hi) = q11EdgeS001G039082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4a8b84088086243b : q11EdgeS001G039082F02AtanPositive.lo = N3.frac (6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1189741e63cfb523 : q11EdgeS001G039082F02AtanPositive.hi = N3.frac (6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F02AtanPositive_exact : atanP q11EdgeS001G039082F02AtanMagnitude = q11EdgeS001G039082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082F02AtanMagnitude q11EdgeS001G039082F02AtanReduced q11EdgeS001G039082F02AtanShifted q11EdgeS001G039082F02AtanPositive
    q11EdgeS001G039082F02AtanReduced_exact q11EdgeS001G039082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F02AtanMagnitude = N3.frac (24575791762926722428189) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (1 : Int) * 699038747550000000000 < (24575791762926722428189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23876753015376722428188 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082F02AtanShifted.lo = N3.frac (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7179613ad977927c
  have hBridge24 : q11EdgeS001G039082F02AtanShifted.hi = N3.frac (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57f226a764c0e92a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (5955913897393681720645684309570945962536050300845294464719861700140569264221534602523984139626197600627512179920222992173296606784285488650970413902731 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233 : Int) * 100000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F02AtanShifted.hi) = N3.frac (6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (5955913897203191827525206555317479751303005808375959175407294038130540354101951462374414821900032540925246340167097875575586544139529230955434905457781 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031 : Int) * 200000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F02AtanShifted.lo) = N3.frac (6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082F02AtanPositive.lo = N3.frac (6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a8b84088086243b
  have hBridge46 : q11EdgeS001G039082F02AtanPositive.hi = N3.frac (6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1189741e63cfb523
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F02AtanShifted.hi) = q11EdgeS001G039082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F02AtanShifted.lo) = q11EdgeS001G039082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082F02AtanValue_exact : atanI q11EdgeS001G039082F02AtanArgument = q11EdgeS001G039082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082F02AtanArgument q11EdgeS001G039082F02AtanMagnitude q11EdgeS001G039082F02AtanPositive q11EdgeS001G039082F02AtanValue
    q11EdgeS001G039082F02AtanMagnitude_exact q11EdgeS001G039082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F02AtanArgument = N3.frac (24575791762926722428189) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (0 : Int) * 699038747550000000000 ≤ (24575791762926722428189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24575791762926722428189 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F02AtanPositive.lo = N3.frac (6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a8b84088086243b
  have hBridge10 : q11EdgeS001G039082F02AtanPositive.hi = N3.frac (6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1189741e63cfb523
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1695842527437 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3568071605231707260068174859021731278950548567796529358649587399168002290359237202437692471413314701350368748351920685277204596507802678263920526350125907117822967808 rfl
  have hInt13 : (6161515452667794914906543073998690697595990482447477315656570971820224707230520686396392221957500154430893325949655174060634356829827047750645186370032126725664171233 : Int) * 1099511627776 < ((1695842527437 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 426790992750789048527962845979211227937110617895050910965490022602590606661681614560011744850747680493222277567504352459313984869286549338972683249874092882177032191 rfl
  have hBridge14 : (rdn q11EdgeS001G039082F02AtanPositive.lo) = N3.frac (1695842527437) 1099511627776 := root129_rdn_cert (1695842527437 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1695842527439 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3568071632585161973599662921321058953834579745440449278361411819259643253464063804781083275997984523603623982219976364205908919816239136770433622322384224189788717055 rfl
  have hInt17 : (6161515452671428221298596811927824870484816288397815724352519118479769890952397936987712252591861741994700088908590940006521281354961668699206615116092797167877856031 : Int) * 1099511627776 ≤ (1695842527439 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 426790965397334334996474783679883553053079440251130991253665602510949643556855012216620940266077858239967043699448673530609661560850090832459587277615775810211282944 rfl
  have hBridge18 : (rup q11EdgeS001G039082F02AtanPositive.hi) = N3.frac (1695842527439) 1099511627776 := root129_rup_cert (1695842527439 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082F02AtanValue.lo = N3.frac (1695842527437) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G039082F02AtanValue.hi = N3.frac (1695842527439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695842527437 : Int) * 1099511627776 = (1695842527437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082F02AtanPositive.lo) = q11EdgeS001G039082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695842527439 : Int) * 1099511627776 = (1695842527439 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082F02AtanPositive.hi) = q11EdgeS001G039082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082F02 : EV := ⟨⟨((212971969257 : Rat) / 68719476736), ((3407551508231 : Rat) / 1099511627776)⟩, ⟨((3494265539373 : Rat) / 2199023255552), ((3494265539421 : Rat) / 2199023255552)⟩, ⟨((1695842527437 : Rat) / 1099511627776), ((1695842527439 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G039082F02AtU_exact : edge q11EdgeS001G039082F02U q11EdgeS001G039082Y = q11EdgeS001G039082F02 := by
  refine q11Edge082_exact q11EdgeS001G039082F02U q11EdgeS001G039082Y q11EdgeS001G039082F02LogArgument q11EdgeS001G039082F02AtanArgument q11EdgeS001G039082F02LogValue q11EdgeS001G039082F02AtanValue q11EdgeS001G039082F02
    q11EdgeS001G039082F02LogArgument_exact q11EdgeS001G039082F02AtanArgument_exact q11EdgeS001G039082F02LogValue_exact q11EdgeS001G039082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F02U = N3.frac (24575791762926722428189) (5018636378809567805000) := rfl
  have hBridge5 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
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
  have hInt17 : 0 < (5018636378809567805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5018636378809567804999 rfl
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (24575791762926722428189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24575791762926722428189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082F02LogValue.lo = N3.frac (3494265539373) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082F02LogValue.hi = N3.frac (3494265539421) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3494265539373 : Int) * (2199023255552 : Int) = (3494265539373 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.lo) = N3.frac (3494265539373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3494265539421 : Int) * (2199023255552 : Int) = (3494265539421 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.hi) = N3.frac (3494265539421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082F02AtanValue.lo = N3.frac (1695842527437) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G039082F02AtanValue.hi = N3.frac (1695842527439) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3494265539373 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1295242283821 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.lo) - (1 : Rat)) = N3.frac (1295242283821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24575791762926722428189 : Int) * (1295242283821 : Int) * (11036098108161516100797186703360000 : Int) = (31831604649722527756957663029030169 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.lo) - (1 : Rat))) = N3.frac (31831604649722527756957663029030169) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (1695842527437 : Int) * (8621951647001184453747802112 : Int) = (1852280681908729674264609375 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082F02AtanValue.lo) = N3.frac (1852280681908729674264609375) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31831604649722527756957663029030169 : Int) * 8621951647001184453747802112 + (1852280681908729674264609375 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (34202523922565701740016363029030169 : Int) * 11036098108161516100797186703360000 * 8621951647001184453747802112 := rfl
  have hBridge57 : ((q11EdgeS001G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F02AtanValue.lo)) = N3.frac (34202523922565701740016363029030169) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3494265539421 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1295242283869 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.hi) - (1 : Rat)) = N3.frac (1295242283869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24575791762926722428189 : Int) * (1295242283869 : Int) * (11036098108161516100797186703360000 : Int) = (31831604650902165761578145705583241 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.hi) - (1 : Rat))) = N3.frac (31831604650902165761578145705583241) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (1695842527439 : Int) * (8621951647001184453747802112 : Int) = (1852280681910914170350703125 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082F02AtanValue.hi) = N3.frac (1852280681910914170350703125) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31831604650902165761578145705583241 : Int) * 8621951647001184453747802112 + (1852280681910914170350703125 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (34202523923748135899627045705583241 : Int) * 11036098108161516100797186703360000 * 8621951647001184453747802112 := rfl
  have hBridge77 : ((q11EdgeS001G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F02AtanValue.hi)) = N3.frac (34202523923748135899627045705583241) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3407551508112 : Int) * 11036098108161516100797186703360000 ≤ (34202523922565701740016363029030169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10031013521283514443105482146054144 rfl
  have hInt80 : (34202523922565701740016363029030169 : Int) * 1099511627776 < ((3407551508112 : Int)+1) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005084586878001657691704557305855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F02AtanValue.lo))) = N3.frac (3407551508112) 1099511627776 := root129_rdn_cert (3407551508112 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3407551508231 : Int)-1) * 11036098108161516100797186703360000 < (34202523923748135899627045705583241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7871544329712918684510154722902015 rfl
  have hInt84 : (34202523923748135899627045705583241 : Int) * 1099511627776 ≤ (3407551508231 : Int) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3164553778448597416287031980457984 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F02AtanValue.hi))) = N3.frac (3407551508231) 1099511627776 := root129_rup_cert (3407551508231 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082F02.g.lo = N3.frac (212971969257) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3407551508112 : Int) * 68719476736 = (212971969257 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F02AtanValue.lo))) = q11EdgeS001G039082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082F02.g.hi = N3.frac (3407551508231) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3407551508231 : Int) * 1099511627776 = (3407551508231 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F02AtanValue.hi))) = q11EdgeS001G039082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082F02.l.lo = N3.frac (3494265539373) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3494265539373 : Int) * 2199023255552 = (3494265539373 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.lo) = q11EdgeS001G039082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082F02.l.hi = N3.frac (3494265539421) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3494265539421 : Int) * 2199023255552 = (3494265539421 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F02LogValue.hi) = q11EdgeS001G039082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082F02.a.lo = N3.frac (1695842527437) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695842527437 : Int) * 1099511627776 = (1695842527437 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G039082F02AtanValue.lo = q11EdgeS001G039082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082F02.a.hi = N3.frac (1695842527439) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695842527439 : Int) * 1099511627776 = (1695842527439 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G039082F02AtanValue.hi = q11EdgeS001G039082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082F02_exact : edge (q11EdgeS001G039082X + frequencyEdge 2) q11EdgeS001G039082Y = q11EdgeS001G039082F02 := by
  rw [q11EdgeS001G039082F02U_exact]
  exact q11EdgeS001G039082F02AtU_exact

end Li2Lean.P0.Q11Data
end
