/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G003.Coordinates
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
def q11EdgeS001G003082F03U : Rat := ((1846916137208248781061 : Rat) / 312848121442548445000)
def q11EdgeS001G003082F03LogArgument : Rat := ((3411669712773010181430305567527392312285721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082F03AtanArgument : Rat := ((1846916137208248781061 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082F03U_exact : q11EdgeS001G003082X + frequencyEdge 3 = q11EdgeS001G003082F03U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 2 + (7 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (1846916137208248781061 : Int) * 312848121442548445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G003082X + frequencyEdge 3) = N3.frac (1846916137208248781061) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082F03U = N3.frac (1846916137208248781061) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1846916137208248781061 : Int) * 312848121442548445000 = (1846916137208248781061 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X + frequencyEdge 3) = q11EdgeS001G003082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082F03LogArgument_exact : q11EdgeS001G003082F03U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082F03LogArgument := by
  have hBridge1 : q11EdgeS001G003082F03U = N3.frac (1846916137208248781061) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846916137208248781061 : Int) * (1846916137208248781061 : Int) * (97873947090131540135292816171918025000000 : Int) = (3411099217880238837547649317527392312285721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082F03U * q11EdgeS001G003082F03U) = N3.frac (3411099217880238837547649317527392312285721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03U ^ 2) = (q11EdgeS001G003082F03U * q11EdgeS001G003082F03U) := pow_two q11EdgeS001G003082F03U
  have hBridge8 : (q11EdgeS001G003082F03U ^ 2) = N3.frac (3411099217880238837547649317527392312285721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3411099217880238837547649317527392312285721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (3411669712773010181430305567527392312285721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082F03U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (3411669712773010181430305567527392312285721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082F03LogArgument = N3.frac (3411669712773010181430305567527392312285721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3411669712773010181430305567527392312285721 : Int) * 97873947090131540135292816171918025000000 = (3411669712773010181430305567527392312285721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082F03U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082F03AtanArgument_exact : q11EdgeS001G003082F03U / q11EdgeS001G003082Y = q11EdgeS001G003082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G003082F03U = N3.frac (1846916137208248781061) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1846916137208248781061 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (1846916137208248781061 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082F03U / q11EdgeS001G003082Y) = N3.frac (1846916137208248781061) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082F03AtanArgument = N3.frac (1846916137208248781061) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1846916137208248781061 : Int) * 23885034912500000000 = (1846916137208248781061 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082F03U / q11EdgeS001G003082Y) = q11EdgeS001G003082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082F03LogK : Int := 5
def q11EdgeS001G003082F03LogDown : Rat := ((149713077655 : Rat) / 137438953472)
def q11EdgeS001G003082F03LogUp : Rat := ((1197704621241 : Rat) / 1099511627776)
def q11EdgeS001G003082F03LogY : Rat := ((12274124183 : Rat) / 287152031127)
theorem q11EdgeS001G003082F03LogK_exact : logRed q11EdgeS001G003082F03LogArgument = q11EdgeS001G003082F03LogK := by
  have hBridge1 : q11EdgeS001G003082F03LogArgument = N3.frac (3411669712773010181430305567527392312285721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-27137390056440233261076030719059307255319 : Int) * 3411669712773010181430305567527392312285721 + (945949504355890617635851710893631352384873 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082F03LogArgument.num = (3411669712773010181430305567527392312285721 : Int) ∧ q11EdgeS001G003082F03LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (-27137390056440233261076030719059307255319) (945949504355890617635851710893631352384873) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3411669712773010181430305567527392312285721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3411669712773010181430305567527392312285721 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3411669712773010181430305567527392312285721 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3131966306884209284329370117501376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3411669712773010181430305567527392312285721 : Int) * 1 * (3131966306884209284329370117501376800000000 : Int) = (3411669712773010181430305567527392312285721 : Int) * 97873947090131540135292816171918025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082F03LogArgument / pow2z (5 : Int)) = N3.frac (3411669712773010181430305567527392312285721) (3131966306884209284329370117501376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3131966306884209284329370117501376800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131966306884209284329370117501376799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3411669712773010181430305567527392312285721 : Int) * 3 ≤ (4 : Int) * 3131966306884209284329370117501376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2292856089217806593026563767423330263142837 rfl
  have hBridge42 : (q11EdgeS001G003082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3131966306884209284329370117501376800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131966306884209284329370117501376799999999 rfl
  have hInt45 : (2 : Int) * 3131966306884209284329370117501376800000000 ≤ (3411669712773010181430305567527392312285721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3971076524550611975632176467579423336857163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G003082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G003082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3411669712773010181430305567527392312285721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G003082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G003082F03LogDown_exact : rdn (q11EdgeS001G003082F03LogArgument / pow2z q11EdgeS001G003082F03LogK) = q11EdgeS001G003082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F03LogArgument = N3.frac (3411669712773010181430305567527392312285721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131966306884209284329370117501376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3411669712773010181430305567527392312285721 : Int) * 1 * (3131966306884209284329370117501376800000000 : Int) = (3411669712773010181430305567527392312285721 : Int) * 97873947090131540135292816171918025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F03LogArgument / pow2z q11EdgeS001G003082F03LogK) = N3.frac (3411669712773010181430305567527392312285721) (3131966306884209284329370117501376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131966306884209284329370117501376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197704621240 : Int) * 3131966306884209284329370117501376800000000 ≤ (3411669712773010181430305567527392312285721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1937317959256658459357813327298387911786496 rfl
  have hInt18 : (3411669712773010181430305567527392312285721 : Int) * 1099511627776 < ((1197704621240 : Int)+1) * 3131966306884209284329370117501376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194648347627550824971556790202988888213503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082F03LogArgument / pow2z q11EdgeS001G003082F03LogK)) = N3.frac (1197704621240) 1099511627776 := root129_rdn_cert (1197704621240 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082F03LogDown = N3.frac (149713077655) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197704621240 : Int) * 137438953472 = (149713077655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082F03LogArgument / pow2z q11EdgeS001G003082F03LogK)) = q11EdgeS001G003082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082F03LogUp_exact : rup (q11EdgeS001G003082F03LogArgument / pow2z q11EdgeS001G003082F03LogK) = q11EdgeS001G003082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F03LogArgument = N3.frac (3411669712773010181430305567527392312285721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131966306884209284329370117501376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3411669712773010181430305567527392312285721 : Int) * 1 * (3131966306884209284329370117501376800000000 : Int) = (3411669712773010181430305567527392312285721 : Int) * 97873947090131540135292816171918025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F03LogArgument / pow2z q11EdgeS001G003082F03LogK) = N3.frac (3411669712773010181430305567527392312285721) (3131966306884209284329370117501376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131966306884209284329370117501376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197704621241 : Int)-1) * 3131966306884209284329370117501376800000000 < (3411669712773010181430305567527392312285721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1937317959256658459357813327298387911786495 rfl
  have hInt18 : (3411669712773010181430305567527392312285721 : Int) * 1099511627776 ≤ (1197704621241 : Int) * 3131966306884209284329370117501376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1194648347627550824971556790202988888213504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082F03LogArgument / pow2z q11EdgeS001G003082F03LogK)) = N3.frac (1197704621241) 1099511627776 := root129_rup_cert (1197704621241 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082F03LogUp = N3.frac (1197704621241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197704621241 : Int) * 1099511627776 = (1197704621241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082F03LogArgument / pow2z q11EdgeS001G003082F03LogK)) = q11EdgeS001G003082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082F03LogY_exact : logCoordinate q11EdgeS001G003082F03LogDown = q11EdgeS001G003082F03LogY := by
  have hBridge1 : q11EdgeS001G003082F03LogDown = N3.frac (149713077655) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((149713077655 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (12274124183 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082F03LogDown - (1 : Rat)) = N3.frac (12274124183) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((149713077655 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (287152031127 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082F03LogDown + (1 : Rat)) = N3.frac (287152031127) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12274124183 : Int) * 137438953472 * (287152031127 : Int) = (12274124183 : Int) * 137438953472 * (287152031127 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082F03LogDown - (1 : Rat)) / (q11EdgeS001G003082F03LogDown + (1 : Rat))) = N3.frac (12274124183) (287152031127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082F03LogDown = ((q11EdgeS001G003082F03LogDown - (1 : Rat)) / (q11EdgeS001G003082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082F03LogDown = N3.frac (12274124183) (287152031127) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt23 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12274124183 : Int) * 287152031127 = (12274124183 : Int) * 287152031127 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082F03LogDown = q11EdgeS001G003082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082F03LogH0 : Rat := ((489466650322827133112880781969699661754604050822846935407566904626166050222026977926712550452039368357050882352734276 : Rat) / 489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955)
def q11EdgeS001G003082F03LogH1 : Rat := ((1979656386430335458524597635769906169792462134104041141362189364605599232683190916333458315289 : Rat) / 5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395)
def q11EdgeS001G003082F03LogH2 : Rat := ((14408144005198472373313228829063874918608197060542724401705311052010016 : Rat) / 71946691922351106116725538867773941823959651589195076076811241974141755)
def q11EdgeS001G003082F03LogH3 : Rat := ((24965291585204466110155559984676537615147119197 : Rat) / 174508682871931049115372970989977427546066007119)
def q11EdgeS001G003082F03LogH4 : Rat := ((33643520959411655353660 : Rat) / 302339726261325781930473)
def q11EdgeS001G003082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082F03LogP1 : Rat := ((150654124459705417489 : Rat) / 82456288980361576890129)
def q11EdgeS001G003082F03LogP2 : Rat := ((22696665216720410151048220140735787065121 : Rat) / 6799039592412898017482063804804315358937636641)
def q11EdgeS001G003082F03LogP3 : Rat := ((3419346226380063503287398098936642306513658537418455335301169 : Rat) / 560623573420917710000458744424212533693192090305416177221905781616689)
def q11EdgeS001G003082F03LogP4 : Rat := ((515138611959886142689617878799630445213368799465619911997664030079079374694744641 : Rat) / 46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881)
def q11EdgeS001G003082F03LogP5 : Rat := ((77607756560204580642366813171333108566812785568151281601434686244950936861365958922366131125150426449 : Rat) / 3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649)
def q11EdgeS001G003082F03LogP6 : Rat := ((11691928615859580487356654832448255033336226442164507668851478769945869757429294133044970953147818713501519774663932766561 : Rat) / 314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721)
theorem q11EdgeS001G003082F03LogH6_exact : hsum (q11EdgeS001G003082F03LogY ^ 2) 6 0 = q11EdgeS001G003082F03LogH6 := by
  have hBridge1 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt2 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge6 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge8 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082F03LogH5_exact : hsum (q11EdgeS001G003082F03LogY ^ 2) 5 1 = q11EdgeS001G003082F03LogH5 := by
  have hBridge1 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt2 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge6 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge8 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150654124459705417489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82456288980361576890129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH6)) = q11EdgeS001G003082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 5 0 q11EdgeS001G003082F03LogH6 q11EdgeS001G003082F03LogH5 q11EdgeS001G003082F03LogH6_exact hBridge32
theorem q11EdgeS001G003082F03LogH4_exact : hsum (q11EdgeS001G003082F03LogY ^ 2) 4 2 = q11EdgeS001G003082F03LogH4 := by
  have hBridge1 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt2 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge6 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge8 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F03LogH4 = N3.frac (33643520959411655353660) (302339726261325781930473) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (907019178783977345791419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150654124459705417489 : Int) * (1 : Int) * (907019178783977345791419 : Int) = (150654124459705417489 : Int) * 82456288980361576890129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH5) = N3.frac (150654124459705417489) (907019178783977345791419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (907019178783977345791419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (302339726261325781930473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 907019178783977345791419 + (150654124459705417489 : Int) * 9) * (302339726261325781930473 : Int) = (33643520959411655353660 : Int) * 9 * 907019178783977345791419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH5)) = N3.frac (33643520959411655353660) (302339726261325781930473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (302339726261325781930473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302339726261325781930473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33643520959411655353660 : Int) * 302339726261325781930473 = (33643520959411655353660 : Int) * 302339726261325781930473 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH5)) = q11EdgeS001G003082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 4 1 q11EdgeS001G003082F03LogH5 q11EdgeS001G003082F03LogH4 q11EdgeS001G003082F03LogH5_exact hBridge32
theorem q11EdgeS001G003082F03LogH3_exact : hsum (q11EdgeS001G003082F03LogY ^ 2) 3 3 = q11EdgeS001G003082F03LogH3 := by
  have hBridge1 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt2 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge6 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge8 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F03LogH3 = N3.frac (24965291585204466110155559984676537615147119197) (174508682871931049115372970989977427546066007119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F03LogH4 = N3.frac (33643520959411655353660) (302339726261325781930473) := rfl
  have hInt19 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302339726261325781930473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24929811838847292730767567284282489649438001017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150654124459705417489 : Int) * (33643520959411655353660 : Int) * (24929811838847292730767567284282489649438001017 : Int) = (5068535193881911341141814342006852244159740 : Int) * 82456288980361576890129 * 302339726261325781930473 := rfl
  have hBridge23 : ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH4) = N3.frac (5068535193881911341141814342006852244159740) (24929811838847292730767567284282489649438001017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24929811838847292730767567284282489649438001017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174508682871931049115372970989977427546066007119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24929811838847292730767567284282489649438001017 + (5068535193881911341141814342006852244159740 : Int) * 7) * (174508682871931049115372970989977427546066007119 : Int) = (24965291585204466110155559984676537615147119197 : Int) * 7 * 24929811838847292730767567284282489649438001017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH4)) = N3.frac (24965291585204466110155559984676537615147119197) (174508682871931049115372970989977427546066007119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174508682871931049115372970989977427546066007119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174508682871931049115372970989977427546066007119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24965291585204466110155559984676537615147119197 : Int) * 174508682871931049115372970989977427546066007119 = (24965291585204466110155559984676537615147119197 : Int) * 174508682871931049115372970989977427546066007119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH4)) = q11EdgeS001G003082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 3 2 q11EdgeS001G003082F03LogH4 q11EdgeS001G003082F03LogH3 q11EdgeS001G003082F03LogH4_exact hBridge32
theorem q11EdgeS001G003082F03LogH2_exact : hsum (q11EdgeS001G003082F03LogY ^ 2) 2 4 = q11EdgeS001G003082F03LogH2 := by
  have hBridge1 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt2 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge6 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge8 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F03LogH2 = N3.frac (14408144005198472373313228829063874918608197060542724401705311052010016) (71946691922351106116725538867773941823959651589195076076811241974141755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F03LogH3 = N3.frac (24965291585204466110155559984676537615147119197) (174508682871931049115372970989977427546066007119) := rfl
  have hInt19 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174508682871931049115372970989977427546066007119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14389338384470221223345107773554788364791930317839015215362248394828351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150654124459705417489 : Int) * (24965291585204466110155559984676537615147119197 : Int) * (14389338384470221223345107773554788364791930317839015215362248394828351 : Int) = (3761124145650229993624211101817310763253348540741837268612531436333 : Int) * 82456288980361576890129 * 174508682871931049115372970989977427546066007119 := rfl
  have hBridge23 : ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH3) = N3.frac (3761124145650229993624211101817310763253348540741837268612531436333) (14389338384470221223345107773554788364791930317839015215362248394828351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14389338384470221223345107773554788364791930317839015215362248394828351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71946691922351106116725538867773941823959651589195076076811241974141755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14389338384470221223345107773554788364791930317839015215362248394828351 + (3761124145650229993624211101817310763253348540741837268612531436333 : Int) * 5) * (71946691922351106116725538867773941823959651589195076076811241974141755 : Int) = (14408144005198472373313228829063874918608197060542724401705311052010016 : Int) * 5 * 14389338384470221223345107773554788364791930317839015215362248394828351 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH3)) = N3.frac (14408144005198472373313228829063874918608197060542724401705311052010016) (71946691922351106116725538867773941823959651589195076076811241974141755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71946691922351106116725538867773941823959651589195076076811241974141755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71946691922351106116725538867773941823959651589195076076811241974141755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14408144005198472373313228829063874918608197060542724401705311052010016 : Int) * 71946691922351106116725538867773941823959651589195076076811241974141755 = (14408144005198472373313228829063874918608197060542724401705311052010016 : Int) * 71946691922351106116725538867773941823959651589195076076811241974141755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH3)) = q11EdgeS001G003082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 2 3 q11EdgeS001G003082F03LogH3 q11EdgeS001G003082F03LogH2 q11EdgeS001G003082F03LogH3_exact hBridge32
theorem q11EdgeS001G003082F03LogH1_exact : hsum (q11EdgeS001G003082F03LogY ^ 2) 1 5 = q11EdgeS001G003082F03LogH1 := by
  have hBridge1 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt2 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge6 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge8 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F03LogH1 = N3.frac (1979656386430335458524597635769906169792462134104041141362189364605599232683190916333458315289) (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F03LogH2 = N3.frac (14408144005198472373313228829063874918608197060542724401705311052010016) (71946691922351106116725538867773941823959651589195076076811241974141755) := rfl
  have hInt19 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71946691922351106116725538867773941823959651589195076076811241974141755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150654124459705417489 : Int) * (14408144005198472373313228829063874918608197060542724401705311052010016 : Int) * (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 : Int) = (2170646320192529156691101795533154336939888463882296233846713472695495160418854197889569824 : Int) * 82456288980361576890129 * 71946691922351106116725538867773941823959651589195076076811241974141755 := rfl
  have hBridge23 : ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH2) = N3.frac (2170646320192529156691101795533154336939888463882296233846713472695495160418854197889569824) (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 + (2170646320192529156691101795533154336939888463882296233846713472695495160418854197889569824 : Int) * 3) * (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 : Int) = (1979656386430335458524597635769906169792462134104041141362189364605599232683190916333458315289 : Int) * 3 * 5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH2)) = N3.frac (1979656386430335458524597635769906169792462134104041141362189364605599232683190916333458315289) (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1979656386430335458524597635769906169792462134104041141362189364605599232683190916333458315289 : Int) * 5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 = (1979656386430335458524597635769906169792462134104041141362189364605599232683190916333458315289 : Int) * 5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH2)) = q11EdgeS001G003082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 1 4 q11EdgeS001G003082F03LogH2 q11EdgeS001G003082F03LogH1 q11EdgeS001G003082F03LogH2_exact hBridge32
theorem q11EdgeS001G003082F03LogH0_exact : hsum (q11EdgeS001G003082F03LogY ^ 2) 0 6 = q11EdgeS001G003082F03LogH0 := by
  have hBridge1 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt2 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge6 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge8 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F03LogH0 = N3.frac (489466650322827133112880781969699661754604050822846935407566904626166050222026977926712550452039368357050882352734276) (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F03LogH1 = N3.frac (1979656386430335458524597635769906169792462134104041141362189364605599232683190916333458315289) (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395) := rfl
  have hInt19 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150654124459705417489 : Int) * (1979656386430335458524597635769906169792462134104041141362189364605599232683190916333458315289 : Int) * (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 : Int) = (298243399628726441138884065644756679699625720343415568855402943298710485910050932112618788246145025805108336689321 : Int) * 82456288980361576890129 * 5932457220330428788103719601923119046366566736920476535385027953398711212568316186406706236395 := rfl
  have hBridge23 : ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH1) = N3.frac (298243399628726441138884065644756679699625720343415568855402943298710485910050932112618788246145025805108336689321) (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 + (298243399628726441138884065644756679699625720343415568855402943298710485910050932112618788246145025805108336689321 : Int) * 1) * (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 : Int) = (489466650322827133112880781969699661754604050822846935407566904626166050222026977926712550452039368357050882352734276 : Int) * 1 * 489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH1)) = N3.frac (489466650322827133112880781969699661754604050822846935407566904626166050222026977926712550452039368357050882352734276) (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (489466650322827133112880781969699661754604050822846935407566904626166050222026977926712550452039368357050882352734276 : Int) * 489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 = (489466650322827133112880781969699661754604050822846935407566904626166050222026977926712550452039368357050882352734276 : Int) * 489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082F03LogY ^ 2) * q11EdgeS001G003082F03LogH1)) = q11EdgeS001G003082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 0 5 q11EdgeS001G003082F03LogH1 q11EdgeS001G003082F03LogH0 q11EdgeS001G003082F03LogH1_exact hBridge32
theorem q11EdgeS001G003082F03LogP0_exact : (q11EdgeS001G003082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082F03LogP0 := by
  have hBridge1 : q11EdgeS001G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082F03LogP1_exact : (q11EdgeS001G003082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082F03LogP1 := by
  have hBridge1 : q11EdgeS001G003082F03LogP1 = N3.frac (150654124459705417489) (82456288980361576890129) := rfl
  have hBridge2 : q11EdgeS001G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt4 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge8 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge10 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (150654124459705417489 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 1 * 82456288980361576890129 := rfl
  have hBridge15 : (q11EdgeS001G003082F03LogP0 * (q11EdgeS001G003082F03LogY ^ 2)) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150654124459705417489 : Int) * 82456288980361576890129 = (150654124459705417489 : Int) * 82456288980361576890129 := rfl
  have hBridge19 : (q11EdgeS001G003082F03LogP0 * (q11EdgeS001G003082F03LogY ^ 2)) = q11EdgeS001G003082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 0 q11EdgeS001G003082F03LogP0 q11EdgeS001G003082F03LogP1 q11EdgeS001G003082F03LogP0_exact hBridge19
theorem q11EdgeS001G003082F03LogP2_exact : (q11EdgeS001G003082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082F03LogP2 := by
  have hBridge1 : q11EdgeS001G003082F03LogP2 = N3.frac (22696665216720410151048220140735787065121) (6799039592412898017482063804804315358937636641) := rfl
  have hBridge2 : q11EdgeS001G003082F03LogP1 = N3.frac (150654124459705417489) (82456288980361576890129) := rfl
  have hBridge3 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt4 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge8 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge10 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge9.trans hBridge8
  have hInt11 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6799039592412898017482063804804315358937636641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150654124459705417489 : Int) * (150654124459705417489 : Int) * (6799039592412898017482063804804315358937636641 : Int) = (22696665216720410151048220140735787065121 : Int) * 82456288980361576890129 * 82456288980361576890129 := rfl
  have hBridge15 : (q11EdgeS001G003082F03LogP1 * (q11EdgeS001G003082F03LogY ^ 2)) = N3.frac (22696665216720410151048220140735787065121) (6799039592412898017482063804804315358937636641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6799039592412898017482063804804315358937636641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6799039592412898017482063804804315358937636641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22696665216720410151048220140735787065121 : Int) * 6799039592412898017482063804804315358937636641 = (22696665216720410151048220140735787065121 : Int) * 6799039592412898017482063804804315358937636641 := rfl
  have hBridge19 : (q11EdgeS001G003082F03LogP1 * (q11EdgeS001G003082F03LogY ^ 2)) = q11EdgeS001G003082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 1 q11EdgeS001G003082F03LogP1 q11EdgeS001G003082F03LogP2 q11EdgeS001G003082F03LogP1_exact hBridge19
theorem q11EdgeS001G003082F03LogP3_exact : (q11EdgeS001G003082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082F03LogP3 := by
  have hBridge1 : q11EdgeS001G003082F03LogP3 = N3.frac (3419346226380063503287398098936642306513658537418455335301169) (560623573420917710000458744424212533693192090305416177221905781616689) := rfl
  have hBridge2 : q11EdgeS001G003082F03LogP2 = N3.frac (22696665216720410151048220140735787065121) (6799039592412898017482063804804315358937636641) := rfl
  have hBridge3 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt4 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge8 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge10 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge9.trans hBridge8
  have hInt11 : (6799039592412898017482063804804315358937636641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (560623573420917710000458744424212533693192090305416177221905781616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22696665216720410151048220140735787065121 : Int) * (150654124459705417489 : Int) * (560623573420917710000458744424212533693192090305416177221905781616689 : Int) = (3419346226380063503287398098936642306513658537418455335301169 : Int) * 6799039592412898017482063804804315358937636641 * 82456288980361576890129 := rfl
  have hBridge15 : (q11EdgeS001G003082F03LogP2 * (q11EdgeS001G003082F03LogY ^ 2)) = N3.frac (3419346226380063503287398098936642306513658537418455335301169) (560623573420917710000458744424212533693192090305416177221905781616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (560623573420917710000458744424212533693192090305416177221905781616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (560623573420917710000458744424212533693192090305416177221905781616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3419346226380063503287398098936642306513658537418455335301169 : Int) * 560623573420917710000458744424212533693192090305416177221905781616689 = (3419346226380063503287398098936642306513658537418455335301169 : Int) * 560623573420917710000458744424212533693192090305416177221905781616689 := rfl
  have hBridge19 : (q11EdgeS001G003082F03LogP2 * (q11EdgeS001G003082F03LogY ^ 2)) = q11EdgeS001G003082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 2 q11EdgeS001G003082F03LogP2 q11EdgeS001G003082F03LogP3 q11EdgeS001G003082F03LogP2_exact hBridge19
theorem q11EdgeS001G003082F03LogP4_exact : (q11EdgeS001G003082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082F03LogP4 := by
  have hBridge1 : q11EdgeS001G003082F03LogP4 = N3.frac (515138611959886142689617878799630445213368799465619911997664030079079374694744641) (46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881) := rfl
  have hBridge2 : q11EdgeS001G003082F03LogP3 = N3.frac (3419346226380063503287398098936642306513658537418455335301169) (560623573420917710000458744424212533693192090305416177221905781616689) := rfl
  have hBridge3 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt4 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge8 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge10 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge9.trans hBridge8
  have hInt11 : (560623573420917710000458744424212533693192090305416177221905781616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3419346226380063503287398098936642306513658537418455335301169 : Int) * (150654124459705417489 : Int) * (46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881 : Int) = (515138611959886142689617878799630445213368799465619911997664030079079374694744641 : Int) * 560623573420917710000458744424212533693192090305416177221905781616689 * 82456288980361576890129 := rfl
  have hBridge15 : (q11EdgeS001G003082F03LogP3 * (q11EdgeS001G003082F03LogY ^ 2)) = N3.frac (515138611959886142689617878799630445213368799465619911997664030079079374694744641) (46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515138611959886142689617878799630445213368799465619911997664030079079374694744641 : Int) * 46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881 = (515138611959886142689617878799630445213368799465619911997664030079079374694744641 : Int) * 46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881 := rfl
  have hBridge19 : (q11EdgeS001G003082F03LogP3 * (q11EdgeS001G003082F03LogY ^ 2)) = q11EdgeS001G003082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 3 q11EdgeS001G003082F03LogP3 q11EdgeS001G003082F03LogP4 q11EdgeS001G003082F03LogP3_exact hBridge19
theorem q11EdgeS001G003082F03LogP5_exact : (q11EdgeS001G003082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082F03LogP5 := by
  have hBridge1 : q11EdgeS001G003082F03LogP5 = N3.frac (77607756560204580642366813171333108566812785568151281601434686244950936861365958922366131125150426449) (3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649) := rfl
  have hBridge2 : q11EdgeS001G003082F03LogP4 = N3.frac (515138611959886142689617878799630445213368799465619911997664030079079374694744641) (46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881) := rfl
  have hBridge3 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt4 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge8 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge10 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge9.trans hBridge8
  have hInt11 : (46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515138611959886142689617878799630445213368799465619911997664030079079374694744641 : Int) * (150654124459705417489 : Int) * (3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649 : Int) = (77607756560204580642366813171333108566812785568151281601434686244950936861365958922366131125150426449 : Int) * 46226939379198146400808204690310018543116104443536180795208010026483463994038827426545762881 * 82456288980361576890129 := rfl
  have hBridge15 : (q11EdgeS001G003082F03LogP4 * (q11EdgeS001G003082F03LogY ^ 2)) = N3.frac (77607756560204580642366813171333108566812785568151281601434686244950936861365958922366131125150426449) (3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77607756560204580642366813171333108566812785568151281601434686244950936861365958922366131125150426449 : Int) * 3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649 = (77607756560204580642366813171333108566812785568151281601434686244950936861365958922366131125150426449 : Int) * 3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649 := rfl
  have hBridge19 : (q11EdgeS001G003082F03LogP4 * (q11EdgeS001G003082F03LogY ^ 2)) = q11EdgeS001G003082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 4 q11EdgeS001G003082F03LogP4 q11EdgeS001G003082F03LogP5 q11EdgeS001G003082F03LogP4_exact hBridge19
theorem q11EdgeS001G003082F03LogP6_exact : (q11EdgeS001G003082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082F03LogP6 := by
  have hBridge1 : q11EdgeS001G003082F03LogP6 = N3.frac (11691928615859580487356654832448255033336226442164507668851478769945869757429294133044970953147818713501519774663932766561) (314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721) := rfl
  have hBridge2 : q11EdgeS001G003082F03LogP5 = N3.frac (77607756560204580642366813171333108566812785568151281601434686244950936861365958922366131125150426449) (3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649) := rfl
  have hBridge3 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hInt4 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge8 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge10 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge9.trans hBridge8
  have hInt11 : (3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77607756560204580642366813171333108566812785568151281601434686244950936861365958922366131125150426449 : Int) * (150654124459705417489 : Int) * (314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721 : Int) = (11691928615859580487356654832448255033336226442164507668851478769945869757429294133044970953147818713501519774663932766561 : Int) * 3811701872128818753286300503148479779804450065733793661080868844282083166774937093464415051925661480503213823501649 * 82456288980361576890129 := rfl
  have hBridge15 : (q11EdgeS001G003082F03LogP5 * (q11EdgeS001G003082F03LogY ^ 2)) = N3.frac (11691928615859580487356654832448255033336226442164507668851478769945869757429294133044970953147818713501519774663932766561) (314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11691928615859580487356654832448255033336226442164507668851478769945869757429294133044970953147818713501519774663932766561 : Int) * 314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721 = (11691928615859580487356654832448255033336226442164507668851478769945869757429294133044970953147818713501519774663932766561 : Int) * 314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721 := rfl
  have hBridge19 : (q11EdgeS001G003082F03LogP5 * (q11EdgeS001G003082F03LogY ^ 2)) = q11EdgeS001G003082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03LogY ^ 2) 5 q11EdgeS001G003082F03LogP5 q11EdgeS001G003082F03LogP6 q11EdgeS001G003082F03LogP5_exact hBridge19
def q11EdgeS001G003082F03LogPositive : QI := ⟨((122020938481 : Rat) / 34359738368), ((1952335015697 : Rat) / 549755813888)⟩
theorem q11EdgeS001G003082F03LogPositive_exact : logPos q11EdgeS001G003082F03LogArgument q11EdgeS001G003082F03LogK = q11EdgeS001G003082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082F03LogArgument q11EdgeS001G003082F03LogK q11EdgeS001G003082F03LogDown q11EdgeS001G003082F03LogUp q11EdgeS001G003082F03LogY q11EdgeS001G003082F03LogH0 q11EdgeS001G003082F03LogP6 q11EdgeS001G003082F03LogPositive
    q11EdgeS001G003082F03LogDown_exact q11EdgeS001G003082F03LogUp_exact q11EdgeS001G003082F03LogY_exact q11EdgeS001G003082F03LogH0_exact q11EdgeS001G003082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F03LogDown = N3.frac (149713077655) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G003082F03LogUp = N3.frac (1197704621241) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082F03LogY = N3.frac (12274124183) (287152031127) := rfl
  have hBridge7 : q11EdgeS001G003082F03LogH0 = N3.frac (489466650322827133112880781969699661754604050822846935407566904626166050222026977926712550452039368357050882352734276) (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955) := rfl
  have hBridge8 : q11EdgeS001G003082F03LogP6 = N3.frac (11691928615859580487356654832448255033336226442164507668851478769945869757429294133044970953147818713501519774663932766561) (314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (149713077655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149713077654 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (287152031127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287152031126 rfl
  have hInt15 : (0 : Int) * 287152031127 ≤ (12274124183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12274124183 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G003082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12274124183 : Int) * (489466650322827133112880781969699661754604050822846935407566904626166050222026977926712550452039368357050882352734276 : Int) * (140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 : Int) = (6007774449499417271469370074770240991589105791794466618793455905262479291603773849048669717192983992819323213647183713224596508 : Int) * 287152031127 * 489168406923198406671741897904054905074904425102503519838711501682867339736116926994599931663793223331245774016044955 := rfl
  have hBridge21 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0) = N3.frac (6007774449499417271469370074770240991589105791794466618793455905262479291603773849048669717192983992819323213647183713224596508) (140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6007774449499417271469370074770240991589105791794466618793455905262479291603773849048669717192983992819323213647183713224596508 : Int) * (140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 : Int) = (12015548898998834542938740149540481983178211583588933237586911810524958583207547698097339434385967985638646427294367426449193016 : Int) * 1 * 140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) = N3.frac (12015548898998834542938740149540481983178211583588933237586911810524958583207547698097339434385967985638646427294367426449193016) (140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (90251536238015530775724602702327695362888358607666716837796026354186372778316916036422266141490470379738236979478873518064426320960309116996058336567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12274124183 : Int) * (11691928615859580487356654832448255033336226442164507668851478769945869757429294133044970953147818713501519774663932766561 : Int) * (90251536238015530775724602702327695362888358607666716837796026354186372778316916036422266141490470379738236979478873518064426320960309116996058336567 : Int) = (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663 : Int) * 287152031127 * 314298791075239110216041744468422004005950297802041417624299395311957064213480589595099298680958517919229013580394243470819669738523322721 := rfl
  have hBridge31 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) = N3.frac (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663) (90251536238015530775724602702327695362888358607666716837796026354186372778316916036422266141490470379738236979478873518064426320960309116996058336567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (287152031127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12274124183 : Int) * (12274124183 : Int) * (82456288980361576890129 : Int) = (150654124459705417489 : Int) * 287152031127 * 287152031127 := rfl
  have hBridge36 : (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) = N3.frac (150654124459705417489) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G003082F03LogY ^ 2) = (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogY) := pow_two q11EdgeS001G003082F03LogY
  have hBridge38 : (q11EdgeS001G003082F03LogY ^ 2) = N3.frac (150654124459705417489) (82456288980361576890129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 82456288980361576890129 - (150654124459705417489 : Int) * 1) * (82456288980361576890129 : Int) = (82305634855901871472640 : Int) * 1 * 82456288980361576890129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2)) = N3.frac (82305634855901871472640) (82456288980361576890129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (90251536238015530775724602702327695362888358607666716837796026354186372778316916036422266141490470379738236979478873518064426320960309116996058336567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (82456288980361576890129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (90086639583785555476958698660404277783169151627698827281690966655498196087084289166972018502541241762165099013899588661934863836556576749228098846720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (82305634855901871472640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663 : Int) * 82456288980361576890129 * (90086639583785555476958698660404277783169151627698827281690966655498196087084289166972018502541241762165099013899588661934863836556576749228098846720 : Int) = (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663 : Int) * 90251536238015530775724602702327695362888358607666716837796026354186372778316916036422266141490470379738236979478873518064426320960309116996058336567 * (82305634855901871472640 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))) = N3.frac (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663) (90086639583785555476958698660404277783169151627698827281690966655498196087084289166972018502541241762165099013899588661934863836556576749228098846720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90086639583785555476958698660404277783169151627698827281690966655498196087084289166972018502541241762165099013899588661934863836556576749228098846720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (45043319791892777738479349330202138891584575813849413640845483327749098043542144583486009251270620881082549506949794330967431918278288374614049423360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663 : Int) * (45043319791892777738479349330202138891584575813849413640845483327749098043542144583486009251270620881082549506949794330967431918278288374614049423360 : Int) = (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663 : Int) * 1 * 90086639583785555476958698660404277783169151627698827281690966655498196087084289166972018502541241762165099013899588661934863836556576749228098846720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2)))) = N3.frac (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663) (45043319791892777738479349330202138891584575813849413640845483327749098043542144583486009251270620881082549506949794330967431918278288374614049423360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G003082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G003082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G003082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G003082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197704621241 : Int) * 137438953472 - (149713077655 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G003082F03LogUp - q11EdgeS001G003082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197704621240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (149713077655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1197704621240 : Int) = (1 : Int) * 1099511627776 * (149713077655 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G003082F03LogUp - q11EdgeS001G003082F03LogDown) / q11EdgeS001G003082F03LogDown) = N3.frac (1) (1197704621240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (45043319791892777738479349330202138891584575813849413640845483327749098043542144583486009251270620881082549506949794330967431918278288374614049423360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((12015548898998834542938740149540481983178211583588933237586911810524958583207547698097339434385967985638646427294367426449193016 : Int) * 45043319791892777738479349330202138891584575813849413640845483327749098043542144583486009251270620881082549506949794330967431918278288374614049423360 - (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663 : Int) * 140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285) * (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 : Int) = (296684214082269538472408282196759107920401653468735515794655347676234549374913314346767932546637227151933080329366572755294738171737180150644140885621 : Int) * 140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 * 45043319791892777738479349330202138891584575813849413640845483327749098043542144583486009251270620881082549506949794330967431918278288374614049423360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))))) = N3.frac (296684214082269538472408282196759107920401653468735515794655347676234549374913314346767932546637227151933080329366572755294738171737180150644140885621) (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G003082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((296684214082269538472408282196759107920401653468735515794655347676234549374913314346767932546637227151933080329366572755294738171737180150644140885621 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720) * (66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 : Int) = (234928503209196036788148993778168816061742651745061452815082287329094894878466540196392378230774769975068221409988952684620564455367664470121864057024894605458804449 : Int) * 3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))))) + ((q11EdgeS001G003082F03LogK : Rat) * L2.lo)) = N3.frac (234928503209196036788148993778168816061742651745061452815082287329094894878466540196392378230774769975068221409988952684620564455367664470121864057024894605458804449) (66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (45043319791892777738479349330202138891584575813849413640845483327749098043542144583486009251270620881082549506949794330967431918278288374614049423360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((12015548898998834542938740149540481983178211583588933237586911810524958583207547698097339434385967985638646427294367426449193016 : Int) * 45043319791892777738479349330202138891584575813849413640845483327749098043542144583486009251270620881082549506949794330967431918278288374614049423360 + (143508183769831794192099242824936940200823648143735434442538891405503693590631243031027297402564201645088952473455287867932463844663 : Int) * 140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285) * (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 : Int) = (296684214082269560572668582750855413503685048509024306721497161811491453525902590794336745503848653930136880324253626098993419083851511812243572963723 : Int) * 140465701611155271171000833938255230161585985743584130894352747150811635222517131786464946138033624564905549131942548715591314285 * 45043319791892777738479349330202138891584575813849413640845483327749098043542144583486009251270620881082549506949794330967431918278288374614049423360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))))) = N3.frac (296684214082269560572668582750855413503685048509024306721497161811491453525902590794336745503848653930136880324253626098993419083851511812243572963723) (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197704621240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((296684214082269560572668582750855413503685048509024306721497161811491453525902590794336745503848653930136880324253626098993419083851511812243572963723 : Int) * 1197704621240 + (1 : Int) * 3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720) * (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 : Int) = (296684214085165379426890693463451222489382007373880136821948119014767429270384957929394310770197081125880508736675761600676368375136399012991089555851 : Int) * 3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 * 1197704621240 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))))) + ((q11EdgeS001G003082F03LogUp - q11EdgeS001G003082F03LogDown) / q11EdgeS001G003082F03LogDown)) = N3.frac (296684214085165379426890693463451222489382007373880136821948119014767429270384957929394310770197081125880508736675761600676368375136399012991089555851) (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G003082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((296684214085165379426890693463451222489382007373880136821948119014767429270384957929394310770197081125880508736675761600676368375136399012991089555851 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720) * (66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 : Int) = (234928503209251270571333504760426102781986008514571196400679379633837038588549493738411455168837887567662168667394202812119160871146299298303501057276037889764880671 : Int) * 3468335623975743885862909898425564694652012337666404850345102216236680549352745132928422712347837807843356312035134163484492257707428204845281805598720 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))))) + ((q11EdgeS001G003082F03LogUp - q11EdgeS001G003082F03LogDown) / q11EdgeS001G003082F03LogDown)) + ((q11EdgeS001G003082F03LogK : Rat) * L2.hi)) = N3.frac (234928503209251270571333504760426102781986008514571196400679379633837038588549493738411455168837887567662168667394202812119160871146299298303501057276037889764880671) (66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904670031392 : Int) * 66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 ≤ (234928503209196036788148993778168816061742651745061452815082287329094894878466540196392378230774769975068221409988952684620564455367664470121864057024894605458804449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32021885072105824479731310543305945202050812993567955105817951170646325565789239005389156534904987733684805001592723014456739155733524684876950602851375030860775424 rfl
  have hInt114 : (234928503209196036788148993778168816061742651745061452815082287329094894878466540196392378230774769975068221409988952684620564455367664470121864057024894605458804449 : Int) * 1099511627776 < ((3904670031392 : Int)+1) * 66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34131367033144417483901461872342795464377034633431038774360542638799638281423459605458749813282226313620422507622329847414832532106521336494543797148624969139224575 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))))) + ((q11EdgeS001G003082F03LogK : Rat) * L2.lo))) = N3.frac (3904670031392) 1099511627776 := root129_rdn_cert (3904670031392 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904670031394 : Int)-1) * 66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 < (234928503209251270571333504760426102781986008514571196400679379633837038588549493738411455168837887567662168667394202812119160871146299298303501057276037889764880671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26598819824283909568356514739578737029589980658802710105197331982228434693756638209301607048991124881117015266790954420631237884971255001989729535235996489609117695 rfl
  have hInt118 : (234928503209251270571333504760426102781986008514571196400679379633837038588549493738411455168837887567662168667394202812119160871146299298303501057276037889764880671 : Int) * 1099511627776 ≤ (3904670031394 : Int) * 66153252105250241963632772415648740666427847626998993880178493809445963847212698610847906348187214047305227509215052861871571687840046021371494400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39554432280966332395276257676070003636837866968196283774981161827217529153456060401546299299196089166188212242424098441240333802868791019381764864764003510390882304 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))))) + ((q11EdgeS001G003082F03LogUp - q11EdgeS001G003082F03LogDown) / q11EdgeS001G003082F03LogDown)) + ((q11EdgeS001G003082F03LogK : Rat) * L2.hi))) = N3.frac (3904670031394) 1099511627776 := root129_rup_cert (3904670031394 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G003082F03LogPositive.lo = N3.frac (122020938481) (34359738368) := rfl
  have hBridge121 : q11EdgeS001G003082F03LogPositive.hi = N3.frac (1952335015697) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904670031392 : Int) * 34359738368 = (122020938481 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))))) + ((q11EdgeS001G003082F03LogK : Rat) * L2.lo))) = q11EdgeS001G003082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904670031394 : Int) * 549755813888 = (1952335015697 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F03LogY * q11EdgeS001G003082F03LogP6) / ((1 : Rat) - (q11EdgeS001G003082F03LogY ^ 2))))) + ((q11EdgeS001G003082F03LogUp - q11EdgeS001G003082F03LogDown) / q11EdgeS001G003082F03LogDown)) + ((q11EdgeS001G003082F03LogK : Rat) * L2.hi))) = q11EdgeS001G003082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G003082F03LogValue : QI := ⟨((122020938481 : Rat) / 34359738368), ((1952335015697 : Rat) / 549755813888)⟩
theorem q11EdgeS001G003082F03LogValue_exact : logI q11EdgeS001G003082F03LogArgument = q11EdgeS001G003082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082F03LogArgument q11EdgeS001G003082F03LogK q11EdgeS001G003082F03LogPositive q11EdgeS001G003082F03LogValue q11EdgeS001G003082F03LogK_exact q11EdgeS001G003082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F03LogArgument = N3.frac (3411669712773010181430305567527392312285721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (3411669712773010181430305567527392312285721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3411669712773010181430305567527392312285720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082F03LogPositive.lo = N3.frac (122020938481) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G003082F03LogPositive.hi = N3.frac (1952335015697) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G003082F03LogValue.lo = N3.frac (122020938481) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G003082F03LogValue.hi = N3.frac (1952335015697) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (122020938481 : Int) * 34359738368 = (122020938481 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G003082F03LogPositive.lo = q11EdgeS001G003082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952335015697 : Int) * 549755813888 = (1952335015697 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G003082F03LogPositive.hi = q11EdgeS001G003082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082F03AtanMagnitude : Rat := ((1846916137208248781061 : Rat) / 23885034912500000000)
def q11EdgeS001G003082F03AtanReduced : Rat := ((23885034912500000000 : Rat) / 1846916137208248781061)
def q11EdgeS001G003082F03AtanRatio : Rat := ((23885034912500000000 : Rat) / 1846916137208248781061)
def q11EdgeS001G003082F03AtanDown : Rat := ((1777413785 : Rat) / 137438953472)
def q11EdgeS001G003082F03AtanUp : Rat := ((14219310281 : Rat) / 1099511627776)
def q11EdgeS001G003082F03AtanIndex : Nat := 0
theorem q11EdgeS001G003082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082F03AtanArgument = q11EdgeS001G003082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082F03AtanArgument = N3.frac (1846916137208248781061) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (1846916137208248781061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846916137208248781061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082F03AtanMagnitude = N3.frac (1846916137208248781061) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1846916137208248781061 : Int) * 23885034912500000000 = (1846916137208248781061 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082F03AtanArgument = q11EdgeS001G003082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082F03AtanMagnitude = q11EdgeS001G003082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G003082F03AtanMagnitude = N3.frac (1846916137208248781061) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (1846916137208248781061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1823031102295748781060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (1846916137208248781061 : Int) = (23885034912500000000 : Int) * 1 * (1846916137208248781061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082F03AtanMagnitude) = N3.frac (23885034912500000000) (1846916137208248781061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082F03AtanReduced = N3.frac (23885034912500000000) (1846916137208248781061) := rfl
  have hInt14 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 1846916137208248781061 = (23885034912500000000 : Int) * 1846916137208248781061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082F03AtanMagnitude) = q11EdgeS001G003082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082F03AtanIndex_exact : atIdx q11EdgeS001G003082F03AtanReduced = q11EdgeS001G003082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G003082F03AtanReduced = N3.frac (23885034912500000000) (1846916137208248781061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1846916137208248781061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1846916137208248781060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 1846916137208248781061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1655835857908248781060 rfl
  have hBridge13 : q11EdgeS001G003082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082F03AtanIndex]
theorem q11EdgeS001G003082F03AtanRatio_exact : (q11EdgeS001G003082F03AtanReduced - (q11EdgeS001G003082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082F03AtanReduced * ((q11EdgeS001G003082F03AtanIndex : Rat) / 4)) = q11EdgeS001G003082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G003082F03AtanReduced = N3.frac (23885034912500000000) (1846916137208248781061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 1846916137208248781061) * (1846916137208248781061 : Int) = (23885034912500000000 : Int) * 1846916137208248781061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082F03AtanReduced - ((q11EdgeS001G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (1846916137208248781061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1846916137208248781061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082F03AtanReduced * ((q11EdgeS001G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082F03AtanReduced * ((q11EdgeS001G003082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (1846916137208248781061 : Int) = (23885034912500000000 : Int) * 1846916137208248781061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082F03AtanReduced - ((q11EdgeS001G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082F03AtanReduced * ((q11EdgeS001G003082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (1846916137208248781061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082F03AtanRatio = N3.frac (23885034912500000000) (1846916137208248781061) := rfl
  have hInt35 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1846916137208248781061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 1846916137208248781061 = (23885034912500000000 : Int) * 1846916137208248781061 := rfl
  have hBridge38 : ((q11EdgeS001G003082F03AtanReduced - ((q11EdgeS001G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082F03AtanReduced * ((q11EdgeS001G003082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082F03AtanDown_exact : rdn q11EdgeS001G003082F03AtanRatio = q11EdgeS001G003082F03AtanDown := by
  have hBridge1 : q11EdgeS001G003082F03AtanRatio = N3.frac (23885034912500000000) (1846916137208248781061) := rfl
  have hInt2 : 0 < (1846916137208248781061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14219310280 : Int) * 1846916137208248781061 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26322336261853392920 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((14219310280 : Int)+1) * 1846916137208248781061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1820593800946395388140 rfl
  have hBridge5 : (rdn q11EdgeS001G003082F03AtanRatio) = N3.frac (14219310280) 1099511627776 := root129_rdn_cert (14219310280 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14219310280 : Int) * 137438953472 = (1777413785 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082F03AtanRatio) = q11EdgeS001G003082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082F03AtanUp_exact : rup q11EdgeS001G003082F03AtanRatio = q11EdgeS001G003082F03AtanUp := by
  have hBridge1 : q11EdgeS001G003082F03AtanRatio = N3.frac (23885034912500000000) (1846916137208248781061) := rfl
  have hInt2 : 0 < (1846916137208248781061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14219310281 : Int)-1) * 1846916137208248781061 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26322336261853392919 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (14219310281 : Int) * 1846916137208248781061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1820593800946395388141 rfl
  have hBridge5 : (rup q11EdgeS001G003082F03AtanRatio) = N3.frac (14219310281) 1099511627776 := root129_rup_cert (14219310281 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082F03AtanUp = N3.frac (14219310281) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14219310281 : Int) * 1099511627776 = (14219310281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082F03AtanRatio) = q11EdgeS001G003082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082F03AtanH0 : Rat := ((238072581183170708667971003012587743978086188365706865220594829345916870136292250402857325344301914777016295540551 : Rat) / (99 * 2 ^ 370))
def q11EdgeS001G003082F03AtanH1 : Rat := ((4200965150855776430487932548270744754978444074146102345664350633051826045711884513568629193 : Rat) / (99 * 2 ^ 296))
def q11EdgeS001G003082F03AtanH2 : Rat := ((667178978397998625466384611438763442663507668817495313519468149963971 : Rat) / (495 * 2 ^ 222))
def q11EdgeS001G003082F03AtanH3 : Rat := ((35319786002331935830794436134123042136270567519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G003082F03AtanH4 : Rat := ((207755692448396417166599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G003082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082F03AtanP1 : Rat := ((3159199763108026225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G003082F03AtanP2 : Rat := ((9980543143221809017847239015287750625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G003082F03AtanP3 : Rat := ((31530529533755774504826146633170410008797354863760140625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G003082F03AtanP4 : Rat := ((99611241433711867393310851191422820140483290575570528587264069172187890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G003082F03AtanP5 : Rat := ((314691810340278938058882549641471202526352597930432927059126333571728310724780254689931640625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G003082F03AtanP6 : Rat := ((994174292679045138778989729997681467548721366091390327825955681732760792355960714976736702417393032519775390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G003082F03AtanH6_exact : hsum (-q11EdgeS001G003082F03AtanDown ^ 2) 6 0 = q11EdgeS001G003082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge8 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (-3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082F03AtanH5_exact : hsum (-q11EdgeS001G003082F03AtanDown ^ 2) 5 1 = q11EdgeS001G003082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge8 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (-3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3159199763108026225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH6)) = q11EdgeS001G003082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F03AtanDown ^ 2) 5 0 q11EdgeS001G003082F03AtanH6 q11EdgeS001G003082F03AtanH5 q11EdgeS001G003082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_94281aab2d0bf33c : q11EdgeS001G003082F03AtanH4 = N3.frac (207755692448396417166599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanH4_exact : hsum (-q11EdgeS001G003082F03AtanDown ^ 2) 4 2 = q11EdgeS001G003082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge8 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (-3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F03AtanH4 = N3.frac (207755692448396417166599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_94281aab2d0bf33c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3159199763108026225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-3159199763108026225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH5) = N3.frac (-3159199763108026225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-3159199763108026225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207755692448396417166599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH5)) = N3.frac (207755692448396417166599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207755692448396417166599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207755692448396417166599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH5)) = q11EdgeS001G003082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F03AtanDown ^ 2) 4 1 q11EdgeS001G003082F03AtanH5 q11EdgeS001G003082F03AtanH4 q11EdgeS001G003082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fdd96c6748b8f6f3 : q11EdgeS001G003082F03AtanH3 = N3.frac (35319786002331935830794436134123042136270567519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanH3_exact : hsum (-q11EdgeS001G003082F03AtanDown ^ 2) 3 3 = q11EdgeS001G003082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge8 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (-3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F03AtanH3 = N3.frac (35319786002331935830794436134123042136270567519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fdd96c6748b8f6f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F03AtanH4 = N3.frac (207755692448396417166599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_94281aab2d0bf33c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3159199763108026225 : Int) * (207755692448396417166599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-656341734367317914020229964566069886058775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH4) = N3.frac (-656341734367317914020229964566069886058775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-656341734367317914020229964566069886058775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35319786002331935830794436134123042136270567519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH4)) = N3.frac (35319786002331935830794436134123042136270567519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35319786002331935830794436134123042136270567519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35319786002331935830794436134123042136270567519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH4)) = q11EdgeS001G003082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F03AtanDown ^ 2) 3 2 q11EdgeS001G003082F03AtanH4 q11EdgeS001G003082F03AtanH3 q11EdgeS001G003082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_51e600dc06261b1d : q11EdgeS001G003082F03AtanH2 = N3.frac (667178978397998625466384611438763442663507668817495313519468149963971) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanH2_exact : hsum (-q11EdgeS001G003082F03AtanDown ^ 2) 2 4 = q11EdgeS001G003082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge8 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (-3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F03AtanH2 = N3.frac (667178978397998625466384611438763442663507668817495313519468149963971) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_51e600dc06261b1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F03AtanH3 = N3.frac (35319786002331935830794436134123042136270567519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fdd96c6748b8f6f3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3159199763108026225 : Int) * (35319786002331935830794436134123042136270567519 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-15940322795941890324802392994483301802331128076771077569240740825 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH3) = N3.frac (-15940322795941890324802392994483301802331128076771077569240740825) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-15940322795941890324802392994483301802331128076771077569240740825 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (667178978397998625466384611438763442663507668817495313519468149963971 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH3)) = N3.frac (667178978397998625466384611438763442663507668817495313519468149963971) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (667178978397998625466384611438763442663507668817495313519468149963971 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (667178978397998625466384611438763442663507668817495313519468149963971 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH3)) = q11EdgeS001G003082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F03AtanDown ^ 2) 2 3 q11EdgeS001G003082F03AtanH3 q11EdgeS001G003082F03AtanH2 q11EdgeS001G003082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cf92a392fe4c755a : q11EdgeS001G003082F03AtanH1 = N3.frac (4200965150855776430487932548270744754978444074146102345664350633051826045711884513568629193) (((99 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanH1_exact : hsum (-q11EdgeS001G003082F03AtanDown ^ 2) 1 5 = q11EdgeS001G003082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge8 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (-3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F03AtanH1 = N3.frac (4200965150855776430487932548270744754978444074146102345664350633051826045711884513568629193) (((99 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cf92a392fe4c755a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F03AtanH2 = N3.frac (667178978397998625466384611438763442663507668817495313519468149963971) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_51e600dc06261b1d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3159199763108026225 : Int) * (667178978397998625466384611438763442663507668817495313519468149963971 : Int) * (((99 * 2 ^ 296 : Nat) : Int) : Int) = (-421550334101122440736684073597702190209487789891171272689043741585385049997442934627895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH2) = N3.frac (-421550334101122440736684073597702190209487789891171272689043741585385049997442934627895) (((99 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 296 : Nat) : Int) + (-421550334101122440736684073597702190209487789891171272689043741585385049997442934627895 : Int) * 3) * (((99 * 2 ^ 296 : Nat) : Int) : Int) = (4200965150855776430487932548270744754978444074146102345664350633051826045711884513568629193 : Int) * 3 * ((99 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH2)) = N3.frac (4200965150855776430487932548270744754978444074146102345664350633051826045711884513568629193) (((99 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (4200965150855776430487932548270744754978444074146102345664350633051826045711884513568629193 : Int) * ((99 * 2 ^ 296 : Nat) : Int) = (4200965150855776430487932548270744754978444074146102345664350633051826045711884513568629193 : Int) * ((99 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH2)) = q11EdgeS001G003082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F03AtanDown ^ 2) 1 4 q11EdgeS001G003082F03AtanH2 q11EdgeS001G003082F03AtanH1 q11EdgeS001G003082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3cf7857734787843 : q11EdgeS001G003082F03AtanH0 = N3.frac (238072581183170708667971003012587743978086188365706865220594829345916870136292250402857325344301914777016295540551) (((99 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanH0_exact : hsum (-q11EdgeS001G003082F03AtanDown ^ 2) 0 6 = q11EdgeS001G003082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge8 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (-3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F03AtanH0 = N3.frac (238072581183170708667971003012587743978086188365706865220594829345916870136292250402857325344301914777016295540551) (((99 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3cf7857734787843
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F03AtanH1 = N3.frac (4200965150855776430487932548270744754978444074146102345664350633051826045711884513568629193) (((99 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cf92a392fe4c755a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3159199763108026225 : Int) * (4200965150855776430487932548270744754978444074146102345664350633051826045711884513568629193 : Int) * (((99 * 2 ^ 370 : Nat) : Int) : Int) = (-13271688109408642552981967528086509151005712422969992227500184132351993726295161718624315952397261549144586425 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH1) = N3.frac (-13271688109408642552981967528086509151005712422969992227500184132351993726295161718624315952397261549144586425) (((99 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 370 : Nat) : Int) + (-13271688109408642552981967528086509151005712422969992227500184132351993726295161718624315952397261549144586425 : Int) * 1) * (((99 * 2 ^ 370 : Nat) : Int) : Int) = (238072581183170708667971003012587743978086188365706865220594829345916870136292250402857325344301914777016295540551 : Int) * 1 * ((99 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH1)) = N3.frac (238072581183170708667971003012587743978086188365706865220594829345916870136292250402857325344301914777016295540551) (((99 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (238072581183170708667971003012587743978086188365706865220594829345916870136292250402857325344301914777016295540551 : Int) * ((99 * 2 ^ 370 : Nat) : Int) = (238072581183170708667971003012587743978086188365706865220594829345916870136292250402857325344301914777016295540551 : Int) * ((99 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082F03AtanDown ^ 2)) * q11EdgeS001G003082F03AtanH1)) = q11EdgeS001G003082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F03AtanDown ^ 2) 0 5 q11EdgeS001G003082F03AtanH1 q11EdgeS001G003082F03AtanH0 q11EdgeS001G003082F03AtanH1_exact hBridge33
theorem q11EdgeS001G003082F03AtanP0_exact : (q11EdgeS001G003082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_027ccd908bfb2584 : q11EdgeS001G003082F03AtanP1 = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanP1_exact : (q11EdgeS001G003082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G003082F03AtanP1 = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_027ccd908bfb2584
  have hBridge2 : q11EdgeS001G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge10 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3159199763108026225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F03AtanP0 * (q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3159199763108026225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (3159199763108026225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F03AtanP0 * (q11EdgeS001G003082F03AtanDown ^ 2)) = q11EdgeS001G003082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03AtanDown ^ 2) 0 q11EdgeS001G003082F03AtanP0 q11EdgeS001G003082F03AtanP1 q11EdgeS001G003082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae02be782e1edd26 : q11EdgeS001G003082F03AtanP2 = N3.frac (9980543143221809017847239015287750625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanP2_exact : (q11EdgeS001G003082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G003082F03AtanP2 = N3.frac (9980543143221809017847239015287750625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ae02be782e1edd26
  have hBridge2 : q11EdgeS001G003082F03AtanP1 = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_027ccd908bfb2584
  have hBridge3 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge10 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3159199763108026225 : Int) * (3159199763108026225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (9980543143221809017847239015287750625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F03AtanP1 * (q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (9980543143221809017847239015287750625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9980543143221809017847239015287750625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (9980543143221809017847239015287750625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F03AtanP1 * (q11EdgeS001G003082F03AtanDown ^ 2)) = q11EdgeS001G003082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03AtanDown ^ 2) 1 q11EdgeS001G003082F03AtanP1 q11EdgeS001G003082F03AtanP2 q11EdgeS001G003082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6b4d0d653cdb189b : q11EdgeS001G003082F03AtanP3 = N3.frac (31530529533755774504826146633170410008797354863760140625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanP3_exact : (q11EdgeS001G003082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G003082F03AtanP3 = N3.frac (31530529533755774504826146633170410008797354863760140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6b4d0d653cdb189b
  have hBridge2 : q11EdgeS001G003082F03AtanP2 = N3.frac (9980543143221809017847239015287750625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ae02be782e1edd26
  have hBridge3 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge10 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9980543143221809017847239015287750625 : Int) * (3159199763108026225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (31530529533755774504826146633170410008797354863760140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F03AtanP2 * (q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (31530529533755774504826146633170410008797354863760140625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31530529533755774504826146633170410008797354863760140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (31530529533755774504826146633170410008797354863760140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F03AtanP2 * (q11EdgeS001G003082F03AtanDown ^ 2)) = q11EdgeS001G003082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03AtanDown ^ 2) 2 q11EdgeS001G003082F03AtanP2 q11EdgeS001G003082F03AtanP3 q11EdgeS001G003082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fcf96f40e9c1b9fc : q11EdgeS001G003082F03AtanP4 = N3.frac (99611241433711867393310851191422820140483290575570528587264069172187890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanP4_exact : (q11EdgeS001G003082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G003082F03AtanP4 = N3.frac (99611241433711867393310851191422820140483290575570528587264069172187890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fcf96f40e9c1b9fc
  have hBridge2 : q11EdgeS001G003082F03AtanP3 = N3.frac (31530529533755774504826146633170410008797354863760140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6b4d0d653cdb189b
  have hBridge3 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge10 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31530529533755774504826146633170410008797354863760140625 : Int) * (3159199763108026225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (99611241433711867393310851191422820140483290575570528587264069172187890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F03AtanP3 * (q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (99611241433711867393310851191422820140483290575570528587264069172187890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99611241433711867393310851191422820140483290575570528587264069172187890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (99611241433711867393310851191422820140483290575570528587264069172187890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F03AtanP3 * (q11EdgeS001G003082F03AtanDown ^ 2)) = q11EdgeS001G003082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03AtanDown ^ 2) 3 q11EdgeS001G003082F03AtanP3 q11EdgeS001G003082F03AtanP4 q11EdgeS001G003082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5b14d5d1d994f93 : q11EdgeS001G003082F03AtanP5 = N3.frac (314691810340278938058882549641471202526352597930432927059126333571728310724780254689931640625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanP5_exact : (q11EdgeS001G003082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G003082F03AtanP5 = N3.frac (314691810340278938058882549641471202526352597930432927059126333571728310724780254689931640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c5b14d5d1d994f93
  have hBridge2 : q11EdgeS001G003082F03AtanP4 = N3.frac (99611241433711867393310851191422820140483290575570528587264069172187890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fcf96f40e9c1b9fc
  have hBridge3 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge10 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99611241433711867393310851191422820140483290575570528587264069172187890625 : Int) * (3159199763108026225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (314691810340278938058882549641471202526352597930432927059126333571728310724780254689931640625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F03AtanP4 * (q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (314691810340278938058882549641471202526352597930432927059126333571728310724780254689931640625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314691810340278938058882549641471202526352597930432927059126333571728310724780254689931640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (314691810340278938058882549641471202526352597930432927059126333571728310724780254689931640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F03AtanP4 * (q11EdgeS001G003082F03AtanDown ^ 2)) = q11EdgeS001G003082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03AtanDown ^ 2) 4 q11EdgeS001G003082F03AtanP4 q11EdgeS001G003082F03AtanP5 q11EdgeS001G003082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_649eecd9b832ab10 : q11EdgeS001G003082F03AtanP6 = N3.frac (994174292679045138778989729997681467548721366091390327825955681732760792355960714976736702417393032519775390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanP6_exact : (q11EdgeS001G003082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G003082F03AtanP6 = N3.frac (994174292679045138778989729997681467548721366091390327825955681732760792355960714976736702417393032519775390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_649eecd9b832ab10
  have hBridge2 : q11EdgeS001G003082F03AtanP5 = N3.frac (314691810340278938058882549641471202526352597930432927059126333571728310724780254689931640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c5b14d5d1d994f93
  have hBridge3 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1777413785 : Int) * (1777413785 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3159199763108026225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F03AtanDown ^ 2) = (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanDown) := pow_two q11EdgeS001G003082F03AtanDown
  have hBridge10 : (q11EdgeS001G003082F03AtanDown ^ 2) = N3.frac (3159199763108026225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314691810340278938058882549641471202526352597930432927059126333571728310724780254689931640625 : Int) * (3159199763108026225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (994174292679045138778989729997681467548721366091390327825955681732760792355960714976736702417393032519775390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F03AtanP5 * (q11EdgeS001G003082F03AtanDown ^ 2)) = N3.frac (994174292679045138778989729997681467548721366091390327825955681732760792355960714976736702417393032519775390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (994174292679045138778989729997681467548721366091390327825955681732760792355960714976736702417393032519775390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (994174292679045138778989729997681467548721366091390327825955681732760792355960714976736702417393032519775390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F03AtanP5 * (q11EdgeS001G003082F03AtanDown ^ 2)) = q11EdgeS001G003082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F03AtanDown ^ 2) 5 q11EdgeS001G003082F03AtanP5 q11EdgeS001G003082F03AtanP6 q11EdgeS001G003082F03AtanP5_exact hBridge19
def q11EdgeS001G003082F03AtanSeries : QI := ⟨((103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Rat) / (1287 * 2 ^ 481)), ((103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Rat) / (1287 * 2 ^ 481))⟩
def q11EdgeS001G003082F03AtanShifted : QI := ⟨((103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Rat) / (1287 * 2 ^ 481)), ((103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Rat) / (1287 * 2 ^ 481))⟩
def q11EdgeS001G003082F03AtanPositive : QI := ⟨((1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877 : Rat) / (122737884521484375 * 2 ^ 481)), ((1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS001G003082F03AtanValue : QI := ⟨((107055644283 : Rat) / 68719476736), ((856445154265 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_43dbf541e5d22f0b : q11EdgeS001G003082F03AtanSeries.lo = N3.frac (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845) (((1287 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1fc0321788d7fea : q11EdgeS001G003082F03AtanSeries.hi = N3.frac (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019) (((1287 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanSeries_exact : atser q11EdgeS001G003082F03AtanRatio = q11EdgeS001G003082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082F03AtanRatio q11EdgeS001G003082F03AtanDown q11EdgeS001G003082F03AtanUp q11EdgeS001G003082F03AtanH0 q11EdgeS001G003082F03AtanP6 q11EdgeS001G003082F03AtanSeries
    q11EdgeS001G003082F03AtanDown_exact q11EdgeS001G003082F03AtanUp_exact q11EdgeS001G003082F03AtanH0_exact q11EdgeS001G003082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F03AtanDown = N3.frac (1777413785) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G003082F03AtanUp = N3.frac (14219310281) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082F03AtanH0 = N3.frac (238072581183170708667971003012587743978086188365706865220594829345916870136292250402857325344301914777016295540551) (((99 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3cf7857734787843
  have hBridge7 : q11EdgeS001G003082F03AtanP6 = N3.frac (994174292679045138778989729997681467548721366091390327825955681732760792355960714976736702417393032519775390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_649eecd9b832ab10
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1777413785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1777413785 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (1777413785 : Int) * (238072581183170708667971003012587743978086188365706865220594829345916870136292250402857325344301914777016295540551 : Int) * (((99 * 2 ^ 407 : Nat) : Int) : Int) = (423153487625499227594670648734849984668701129119314003512222315579155178444300674654710413455192094526563964863409373895535 : Int) * 137438953472 * ((99 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanH0) = N3.frac (423153487625499227594670648734849984668701129119314003512222315579155178444300674654710413455192094526563964863409373895535) (((99 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1777413785 : Int) * (994174292679045138778989729997681467548721366091390327825955681732760792355960714976736702417393032519775390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1767059092500359410303014414471307058460127515214868738493522709510881718441007201718107769192117199763602064400634765625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanP6) = N3.frac (1767059092500359410303014414471307058460127515214868738493522709510881718441007201718107769192117199763602064400634765625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1767059092500359410303014414471307058460127515214868738493522709510881718441007201718107769192117199763602064400634765625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1767059092500359410303014414471307058460127515214868738493522709510881718441007201718107769192117199763602064400634765625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanP6) / (13 : Rat)) = N3.frac (1767059092500359410303014414471307058460127515214868738493522709510881718441007201718107769192117199763602064400634765625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((423153487625499227594670648734849984668701129119314003512222315579155178444300674654710413455192094526563964863409373895535 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1767059092500359410303014414471307058460127515214868738493522709510881718441007201718107769192117199763602064400634765625 : Int) * ((99 * 2 ^ 407 : Nat) : Int)) * (((1287 * 2 ^ 481 : Nat) : Int) : Int) = (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Int) * ((99 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanH0) - ((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanP6) / (13 : Rat))) = N3.frac (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845) (((1287 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((423153487625499227594670648734849984668701129119314003512222315579155178444300674654710413455192094526563964863409373895535 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1767059092500359410303014414471307058460127515214868738493522709510881718441007201718107769192117199763602064400634765625 : Int) * ((99 * 2 ^ 407 : Nat) : Int)) * (((1287 * 2 ^ 481 : Nat) : Int) : Int) = (103910864047746741756277025221225039138528793985019545062582492827638522814578126642946214731237871018177605284063381728061689157864244813714659595 : Int) * ((99 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanH0) + ((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanP6) / (13 : Rat))) = N3.frac (103910864047746741756277025221225039138528793985019545062582492827638522814578126642946214731237871018177605284063381728061689157864244813714659595) (((1287 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14219310281 : Int) * 137438953472 - (1777413785 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G003082F03AtanUp - q11EdgeS001G003082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((103910864047746741756277025221225039138528793985019545062582492827638522814578126642946214731237871018177605284063381728061689157864244813714659595 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 481 : Nat) : Int)) * (((1287 * 2 ^ 481 : Nat) : Int) : Int) = (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanH0) + ((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G003082F03AtanUp - q11EdgeS001G003082F03AtanDown)) = N3.frac (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019) (((1287 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082F03AtanSeries.lo = N3.frac (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_43dbf541e5d22f0b
  have hBridge52 : q11EdgeS001G003082F03AtanSeries.hi = N3.frac (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e1fc0321788d7fea
  have hInt53 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) = (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanH0) - ((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanP6) / (13 : Rat))) = q11EdgeS001G003082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) = (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanH0) + ((q11EdgeS001G003082F03AtanDown * q11EdgeS001G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G003082F03AtanUp - q11EdgeS001G003082F03AtanDown)) = q11EdgeS001G003082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9d6d9f01f9af45c4 : q11EdgeS001G003082F03AtanShifted.lo = N3.frac (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845) (((1287 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0a3d1efd53f07ca : q11EdgeS001G003082F03AtanShifted.hi = N3.frac (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019) (((1287 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanShifted_exact : atanS q11EdgeS001G003082F03AtanReduced = q11EdgeS001G003082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082F03AtanReduced q11EdgeS001G003082F03AtanRatio q11EdgeS001G003082F03AtanIndex q11EdgeS001G003082F03AtanSeries q11EdgeS001G003082F03AtanShifted
    q11EdgeS001G003082F03AtanIndex_exact q11EdgeS001G003082F03AtanRatio_exact q11EdgeS001G003082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F03AtanSeries.lo = N3.frac (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_43dbf541e5d22f0b
  have hBridge5 : q11EdgeS001G003082F03AtanSeries.hi = N3.frac (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e1fc0321788d7fea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) + (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Int) * 1) * (((1287 * 2 ^ 481 : Nat) : Int) : Int) = (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Int) * 1 * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082F03AtanSeries.lo) = N3.frac (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845) (((1287 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) + (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Int) * 1) * (((1287 * 2 ^ 481 : Nat) : Int) : Int) = (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Int) * 1 * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082F03AtanSeries.hi) = N3.frac (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019) (((1287 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082F03AtanShifted.lo = N3.frac (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9d6d9f01f9af45c4
  have hBridge17 : q11EdgeS001G003082F03AtanShifted.hi = N3.frac (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e0a3d1efd53f07ca
  have hInt18 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) = (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082F03AtanSeries.lo) = q11EdgeS001G003082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) = (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082F03AtanSeries.hi) = q11EdgeS001G003082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1a3e7b00c314b365 : q11EdgeS001G003082F03AtanPositive.lo = N3.frac (1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff5044c267952b2f : q11EdgeS001G003082F03AtanPositive.hi = N3.frac (1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F03AtanPositive_exact : atanP q11EdgeS001G003082F03AtanMagnitude = q11EdgeS001G003082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082F03AtanMagnitude q11EdgeS001G003082F03AtanReduced q11EdgeS001G003082F03AtanShifted q11EdgeS001G003082F03AtanPositive
    q11EdgeS001G003082F03AtanReduced_exact q11EdgeS001G003082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F03AtanMagnitude = N3.frac (1846916137208248781061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (1846916137208248781061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1823031102295748781060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082F03AtanShifted.lo = N3.frac (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9d6d9f01f9af45c4
  have hBridge24 : q11EdgeS001G003082F03AtanShifted.hi = N3.frac (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019) (((1287 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e0a3d1efd53f07ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) - (103910864055054877991968010128545193363152714576528423431368261136875068801652210735148895413431682598401149884662611144524693618805331003527371019 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877 : Int) * 100000000000000000000 * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082F03AtanShifted.hi) = N3.frac (1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 481 : Nat) : Int) - (103910864047746741756276675343524724067365553988165479743784917722390510270567904925449731576657619698751665098725081688856135964655493488031065845 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739 : Int) * 200000000000000000000 * ((1287 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082F03AtanShifted.lo) = N3.frac (1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082F03AtanPositive.lo = N3.frac (1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a3e7b00c314b365
  have hBridge46 : q11EdgeS001G003082F03AtanPositive.hi = N3.frac (1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ff5044c267952b2f
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082F03AtanShifted.hi) = q11EdgeS001G003082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082F03AtanShifted.lo) = q11EdgeS001G003082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082F03AtanValue_exact : atanI q11EdgeS001G003082F03AtanArgument = q11EdgeS001G003082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082F03AtanArgument q11EdgeS001G003082F03AtanMagnitude q11EdgeS001G003082F03AtanPositive q11EdgeS001G003082F03AtanValue
    q11EdgeS001G003082F03AtanMagnitude_exact q11EdgeS001G003082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F03AtanArgument = N3.frac (1846916137208248781061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (1846916137208248781061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846916137208248781061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082F03AtanPositive.lo = N3.frac (1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a3e7b00c314b365
  have hBridge10 : q11EdgeS001G003082F03AtanPositive.hi = N3.frac (1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ff5044c267952b2f
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1712890308528 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 702873565968335156011075383702183945029892719244042210690657175347536749359439422235862004799531432000574128666539085775428364027555680735475208199138270408343552 rfl
  have hInt13 : (1193812916901024893554998322336772201002090081989459592018716862395083668313970360691430575359069963995360528640194291160521827492197468411852138833106530372059877 : Int) * 1099511627776 < ((1712890308528 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63440060179255863006738419921741270786308645198748368371944869146682730747112387665343812354916918311219629793172050788147675229349688677747191800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS001G003082F03AtanPositive.lo) = N3.frac (1712890308528) 1099511627776 := root129_rdn_cert (1712890308528 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1712890308530 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 702873570181225555709358528015165639141137667719209135304135559547338964863722850238392317686137506402142109110730462759804138424418289910029709058772085415870463 rfl
  have hInt17 : (1193812916901721851741707558350908256882986489778289490284800370076985861120466185112366940306902495583971923935562931213745964822985350334780064002192265715219739 : Int) * 1099511627776 ≤ (1712890308530 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63440055966365463308455275608759576675063696723581443758466484946880515242828959662813499468310843909651649348980673803771900832487079503192690941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS001G003082F03AtanPositive.hi) = N3.frac (1712890308530) 1099511627776 := root129_rup_cert (1712890308530 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082F03AtanValue.lo = N3.frac (107055644283) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G003082F03AtanValue.hi = N3.frac (856445154265) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712890308528 : Int) * 68719476736 = (107055644283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082F03AtanPositive.lo) = q11EdgeS001G003082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712890308530 : Int) * 549755813888 = (856445154265 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082F03AtanPositive.hi) = q11EdgeS001G003082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082F03 : EV := ⟨⟨((2582732021383 : Rat) / 549755813888), ((5165464042773 : Rat) / 1099511627776)⟩, ⟨((122020938481 : Rat) / 68719476736), ((1952335015697 : Rat) / 1099511627776)⟩, ⟨((107055644283 : Rat) / 68719476736), ((856445154265 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G003082F03AtU_exact : edge q11EdgeS001G003082F03U q11EdgeS001G003082Y = q11EdgeS001G003082F03 := by
  refine q11Edge082_exact q11EdgeS001G003082F03U q11EdgeS001G003082Y q11EdgeS001G003082F03LogArgument q11EdgeS001G003082F03AtanArgument q11EdgeS001G003082F03LogValue q11EdgeS001G003082F03AtanValue q11EdgeS001G003082F03
    q11EdgeS001G003082F03LogArgument_exact q11EdgeS001G003082F03AtanArgument_exact q11EdgeS001G003082F03LogValue_exact q11EdgeS001G003082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F03U = N3.frac (1846916137208248781061) (312848121442548445000) := rfl
  have hBridge5 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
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
  have hInt17 : 0 < (312848121442548445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312848121442548444999 rfl
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (1846916137208248781061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846916137208248781061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082F03LogValue.lo = N3.frac (122020938481) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G003082F03LogValue.hi = N3.frac (1952335015697) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (122020938481 : Int) * (68719476736 : Int) = (122020938481 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.lo) = N3.frac (122020938481) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952335015697 : Int) * (1099511627776 : Int) = (1952335015697 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.hi) = N3.frac (1952335015697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082F03AtanValue.lo = N3.frac (107055644283) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G003082F03AtanValue.hi = N3.frac (856445154265) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((122020938481 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (53301461745 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.lo) - (1 : Rat)) = N3.frac (53301461745) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4299751840674502125346095104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1846916137208248781061 : Int) * (53301461745 : Int) * (4299751840674502125346095104000 : Int) = (19688665966725728700433154402289 : Int) * 312848121442548445000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.lo) - (1 : Rat))) = N3.frac (19688665966725728700433154402289) (4299751840674502125346095104000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134367245021078191417065472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (107055644283 : Int) * (134367245021078191417065472 : Int) = (15981423757997725188984375 : Int) * 62569624288509689 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082F03AtanValue.lo) = N3.frac (15981423757997725188984375) (134367245021078191417065472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4299751840674502125346095104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134367245021078191417065472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4299751840674502125346095104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((19688665966725728700433154402289 : Int) * 134367245021078191417065472 + (15981423757997725188984375 : Int) * 4299751840674502125346095104000) * (4299751840674502125346095104000 : Int) = (20200071526981655906480654402289 : Int) * 4299751840674502125346095104000 * 134367245021078191417065472 := rfl
  have hBridge57 : ((q11EdgeS001G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F03AtanValue.lo)) = N3.frac (20200071526981655906480654402289) (4299751840674502125346095104000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952335015697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852823387921 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.hi) - (1 : Rat)) = N3.frac (852823387921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1846916137208248781061 : Int) * (852823387921 : Int) * (343980147253960170027687608320000 : Int) = (1575093277339905212171860600964181 : Int) * 312848121442548445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.hi) - (1 : Rat))) = N3.frac (1575093277339905212171860600964181) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (856445154265 : Int) * (1074937960168625531336523776 : Int) = (127851390064131082980078125 : Int) * 62569624288509689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082F03AtanValue.hi) = N3.frac (127851390064131082980078125) (1074937960168625531336523776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1575093277339905212171860600964181 : Int) * 1074937960168625531336523776 + (127851390064131082980078125 : Int) * 343980147253960170027687608320000) * (343980147253960170027687608320000 : Int) = (1616005722160427158725485600964181 : Int) * 343980147253960170027687608320000 * 1074937960168625531336523776 := rfl
  have hBridge77 : ((q11EdgeS001G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F03AtanValue.hi)) = N3.frac (1616005722160427158725485600964181) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4299751840674502125346095104000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5165464042766 : Int) * 4299751840674502125346095104000 ≤ (20200071526981655906480654402289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2166725141969456475119512715264 rfl
  have hInt80 : (20200071526981655906480654402289 : Int) * 1099511627776 < ((5165464042766 : Int)+1) * 4299751840674502125346095104000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2133026698705045650226582388735 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F03AtanValue.lo))) = N3.frac (5165464042766) 1099511627776 := root129_rdn_cert (5165464042766 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343980147253960170027687608320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5165464042773 : Int)-1) * 343980147253960170027687608320000 < (1616005722160427158725485600964181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192686643453658204861383317651455 rfl
  have hInt84 : (1616005722160427158725485600964181 : Int) * 1099511627776 ≤ (5165464042773 : Int) * 343980147253960170027687608320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151293503800301965166304290668544 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F03AtanValue.hi))) = N3.frac (5165464042773) 1099511627776 := root129_rup_cert (5165464042773 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082F03.g.lo = N3.frac (2582732021383) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5165464042766 : Int) * 549755813888 = (2582732021383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F03AtanValue.lo))) = q11EdgeS001G003082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082F03.g.hi = N3.frac (5165464042773) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5165464042773 : Int) * 1099511627776 = (5165464042773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F03AtanValue.hi))) = q11EdgeS001G003082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082F03.l.lo = N3.frac (122020938481) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (122020938481 : Int) * 68719476736 = (122020938481 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.lo) = q11EdgeS001G003082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082F03.l.hi = N3.frac (1952335015697) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952335015697 : Int) * 1099511627776 = (1952335015697 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F03LogValue.hi) = q11EdgeS001G003082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082F03.a.lo = N3.frac (107055644283) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107055644283 : Int) * 68719476736 = (107055644283 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G003082F03AtanValue.lo = q11EdgeS001G003082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082F03.a.hi = N3.frac (856445154265) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856445154265 : Int) * 549755813888 = (856445154265 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G003082F03AtanValue.hi = q11EdgeS001G003082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082F03_exact : edge (q11EdgeS001G003082X + frequencyEdge 3) q11EdgeS001G003082Y = q11EdgeS001G003082F03 := by
  rw [q11EdgeS001G003082F03U_exact]
  exact q11EdgeS001G003082F03AtU_exact

end Li2Lean.P0.Q11Data
end
