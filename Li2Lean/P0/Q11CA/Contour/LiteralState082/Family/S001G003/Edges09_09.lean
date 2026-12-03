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
def q11EdgeS001G003082F00U : Rat := ((908371772880603446061 : Rat) / 312848121442548445000)
def q11EdgeS001G003082F00LogArgument : Rat := ((825709772659021954113592659398508536415721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082F00AtanArgument : Rat := ((908371772880603446061 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082F00U_exact : q11EdgeS001G003082X + frequencyEdge 0 = q11EdgeS001G003082F00U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 2 + (1 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (908371772880603446061 : Int) * 312848121442548445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G003082X + frequencyEdge 0) = N3.frac (908371772880603446061) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082F00U = N3.frac (908371772880603446061) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908371772880603446061 : Int) * 312848121442548445000 = (908371772880603446061 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X + frequencyEdge 0) = q11EdgeS001G003082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082F00LogArgument_exact : q11EdgeS001G003082F00U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082F00LogArgument := by
  have hBridge1 : q11EdgeS001G003082F00U = N3.frac (908371772880603446061) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908371772880603446061 : Int) * (908371772880603446061 : Int) * (97873947090131540135292816171918025000000 : Int) = (825139277766250610230936409398508536415721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082F00U * q11EdgeS001G003082F00U) = N3.frac (825139277766250610230936409398508536415721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00U ^ 2) = (q11EdgeS001G003082F00U * q11EdgeS001G003082F00U) := pow_two q11EdgeS001G003082F00U
  have hBridge8 : (q11EdgeS001G003082F00U ^ 2) = N3.frac (825139277766250610230936409398508536415721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((825139277766250610230936409398508536415721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (825709772659021954113592659398508536415721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082F00U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (825709772659021954113592659398508536415721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082F00LogArgument = N3.frac (825709772659021954113592659398508536415721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (825709772659021954113592659398508536415721 : Int) * 97873947090131540135292816171918025000000 = (825709772659021954113592659398508536415721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082F00U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082F00AtanArgument_exact : q11EdgeS001G003082F00U / q11EdgeS001G003082Y = q11EdgeS001G003082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G003082F00U = N3.frac (908371772880603446061) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908371772880603446061 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (908371772880603446061 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082F00U / q11EdgeS001G003082Y) = N3.frac (908371772880603446061) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082F00AtanArgument = N3.frac (908371772880603446061) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908371772880603446061 : Int) * 23885034912500000000 = (908371772880603446061 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082F00U / q11EdgeS001G003082Y) = q11EdgeS001G003082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082F00LogK : Int := 3
def q11EdgeS001G003082F00LogDown : Rat := ((18117162815 : Rat) / 17179869184)
def q11EdgeS001G003082F00LogUp : Rat := ((1159498420161 : Rat) / 1099511627776)
def q11EdgeS001G003082F00LogY : Rat := ((937293631 : Rat) / 35297031999)
theorem q11EdgeS001G003082F00LogK_exact : logRed q11EdgeS001G003082F00LogArgument = q11EdgeS001G003082F00LogK := by
  have hBridge1 : q11EdgeS001G003082F00LogArgument = N3.frac (825709772659021954113592659398508536415721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2756033853924159753770033125942799814681 : Int) * 825709772659021954113592659398508536415721 + (-23251173112172762676475131841981098601631 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082F00LogArgument.num = (825709772659021954113592659398508536415721 : Int) ∧ q11EdgeS001G003082F00LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (2756033853924159753770033125942799814681) (-23251173112172762676475131841981098601631) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 825709772659021954113592659398508536415721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (825709772659021954113592659398508536415721 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 825709772659021954113592659398508536415721 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (782991576721052321082342529375344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (825709772659021954113592659398508536415721 : Int) * 1 * (782991576721052321082342529375344200000000 : Int) = (825709772659021954113592659398508536415721 : Int) * 97873947090131540135292816171918025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082F00LogArgument / pow2z (3 : Int)) = N3.frac (825709772659021954113592659398508536415721) (782991576721052321082342529375344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (782991576721052321082342529375344200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782991576721052321082342529375344199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (825709772659021954113592659398508536415721 : Int) * 3 ≤ (4 : Int) * 782991576721052321082342529375344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654836988907143421988592139305851190752837 rfl
  have hBridge42 : (q11EdgeS001G003082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (782991576721052321082342529375344200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782991576721052321082342529375344199999999 rfl
  have hInt45 : (2 : Int) * 782991576721052321082342529375344200000000 ≤ (825709772659021954113592659398508536415721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911146164534961220176092919444837209247163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G003082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G003082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 825709772659021954113592659398508536415721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G003082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G003082F00LogDown_exact : rdn (q11EdgeS001G003082F00LogArgument / pow2z q11EdgeS001G003082F00LogK) = q11EdgeS001G003082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F00LogArgument = N3.frac (825709772659021954113592659398508536415721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782991576721052321082342529375344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825709772659021954113592659398508536415721 : Int) * 1 * (782991576721052321082342529375344200000000 : Int) = (825709772659021954113592659398508536415721 : Int) * 97873947090131540135292816171918025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F00LogArgument / pow2z q11EdgeS001G003082F00LogK) = N3.frac (825709772659021954113592659398508536415721) (782991576721052321082342529375344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782991576721052321082342529375344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159498420160 : Int) * 782991576721052321082342529375344200000000 ≤ (825709772659021954113592659398508536415721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224529271879420059968874384861697346666496 rfl
  have hInt18 : (825709772659021954113592659398508536415721 : Int) * 1099511627776 < ((1159498420160 : Int)+1) * 782991576721052321082342529375344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558462304841632261113468144513646853333503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082F00LogArgument / pow2z q11EdgeS001G003082F00LogK)) = N3.frac (1159498420160) 1099511627776 := root129_rdn_cert (1159498420160 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082F00LogDown = N3.frac (18117162815) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159498420160 : Int) * 17179869184 = (18117162815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082F00LogArgument / pow2z q11EdgeS001G003082F00LogK)) = q11EdgeS001G003082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082F00LogUp_exact : rup (q11EdgeS001G003082F00LogArgument / pow2z q11EdgeS001G003082F00LogK) = q11EdgeS001G003082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F00LogArgument = N3.frac (825709772659021954113592659398508536415721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782991576721052321082342529375344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825709772659021954113592659398508536415721 : Int) * 1 * (782991576721052321082342529375344200000000 : Int) = (825709772659021954113592659398508536415721 : Int) * 97873947090131540135292816171918025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F00LogArgument / pow2z q11EdgeS001G003082F00LogK) = N3.frac (825709772659021954113592659398508536415721) (782991576721052321082342529375344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782991576721052321082342529375344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159498420161 : Int)-1) * 782991576721052321082342529375344200000000 < (825709772659021954113592659398508536415721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224529271879420059968874384861697346666495 rfl
  have hInt18 : (825709772659021954113592659398508536415721 : Int) * 1099511627776 ≤ (1159498420161 : Int) * 782991576721052321082342529375344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 558462304841632261113468144513646853333504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082F00LogArgument / pow2z q11EdgeS001G003082F00LogK)) = N3.frac (1159498420161) 1099511627776 := root129_rup_cert (1159498420161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082F00LogUp = N3.frac (1159498420161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159498420161 : Int) * 1099511627776 = (1159498420161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082F00LogArgument / pow2z q11EdgeS001G003082F00LogK)) = q11EdgeS001G003082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082F00LogY_exact : logCoordinate q11EdgeS001G003082F00LogDown = q11EdgeS001G003082F00LogY := by
  have hBridge1 : q11EdgeS001G003082F00LogDown = N3.frac (18117162815) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((18117162815 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (937293631 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082F00LogDown - (1 : Rat)) = N3.frac (937293631) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((18117162815 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (35297031999 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082F00LogDown + (1 : Rat)) = N3.frac (35297031999) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (937293631 : Int) * 17179869184 * (35297031999 : Int) = (937293631 : Int) * 17179869184 * (35297031999 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082F00LogDown - (1 : Rat)) / (q11EdgeS001G003082F00LogDown + (1 : Rat))) = N3.frac (937293631) (35297031999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082F00LogDown = ((q11EdgeS001G003082F00LogDown - (1 : Rat)) / (q11EdgeS001G003082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082F00LogDown = N3.frac (937293631) (35297031999) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt23 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (937293631 : Int) * 35297031999 = (937293631 : Int) * 35297031999 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082F00LogDown = q11EdgeS001G003082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082F00LogH0 : Rat := ((128440567922208195142326021784346160949361987065597516910064285414846316381229128148161635842729198233779628 : Rat) / 128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265)
def q11EdgeS001G003082F00LogH1 : Rat := ((34370533330346568110558668406483831460562904509891402094309138127204411643847295812083 : Rat) / 103067971645839346698828406263348090036772188080444499898877552122669189190053762382265)
def q11EdgeS001G003082F00LogH2 : Rat := ((16553740929721137640254651509524201072373958194084080799761975648 : Rat) / 82727014587833521025588084554232742429820419512499995219717342265)
def q11EdgeS001G003082F00LogH3 : Rat := ((1898196584438306626772545344376916505729599 : Rat) / 13280088534451894229468092243132972622460453)
def q11EdgeS001G003082F00LogH4 : Rat := ((169291257055298120660 : Rat) / 1522742794146969921779)
def q11EdgeS001G003082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082F00LogP1 : Rat := ((878519350713164161 : Rat) / 1245880467938429936001)
def q11EdgeS001G003082F00LogP2 : Rat := ((771796249577479530838633820534833921 : Rat) / 1552218140390481143704062729716840955872001)
def q11EdgeS001G003082F00LogP3 : Rat := ((678037940061662516863531333009486863642820754544305281 : Rat) / 1933878263092212179818942236332713459398399417175324563577808001)
def q11EdgeS001G003082F00LogP4 : Rat := ((595669450861863072884557422484256617883951825599126288753663763052234241 : Rat) / 2409381155357283429323261445117228078781687513568832465168566153516942084962295744001)
def q11EdgeS001G003082F00LogP5 : Rat := ((523307139210830990736775317109141753238915139858563886831600221287253194704312781658236801 : Rat) / 3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001)
def q11EdgeS001G003082F00LogP6 : Rat := ((459735448163062651822530358304358232984962147252404586060201358882290959998794571734956984573471986924488961 : Rat) / 3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001)
theorem q11EdgeS001G003082F00LogH6_exact : hsum (q11EdgeS001G003082F00LogY ^ 2) 6 0 = q11EdgeS001G003082F00LogH6 := by
  have hBridge1 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt2 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge6 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge8 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082F00LogH5_exact : hsum (q11EdgeS001G003082F00LogY ^ 2) 5 1 = q11EdgeS001G003082F00LogH5 := by
  have hBridge1 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt2 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge6 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge8 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878519350713164161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1245880467938429936001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH6)) = q11EdgeS001G003082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 5 0 q11EdgeS001G003082F00LogH6 q11EdgeS001G003082F00LogH5 q11EdgeS001G003082F00LogH6_exact hBridge32
theorem q11EdgeS001G003082F00LogH4_exact : hsum (q11EdgeS001G003082F00LogY ^ 2) 4 2 = q11EdgeS001G003082F00LogH4 := by
  have hBridge1 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt2 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge6 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge8 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F00LogH4 = N3.frac (169291257055298120660) (1522742794146969921779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13704685147322729296011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878519350713164161 : Int) * (1 : Int) * (13704685147322729296011 : Int) = (878519350713164161 : Int) * 1245880467938429936001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH5) = N3.frac (878519350713164161) (13704685147322729296011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13704685147322729296011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1522742794146969921779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13704685147322729296011 + (878519350713164161 : Int) * 9) * (1522742794146969921779 : Int) = (169291257055298120660 : Int) * 9 * 13704685147322729296011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH5)) = N3.frac (169291257055298120660) (1522742794146969921779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1522742794146969921779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1522742794146969921779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169291257055298120660 : Int) * 1522742794146969921779 = (169291257055298120660 : Int) * 1522742794146969921779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH5)) = q11EdgeS001G003082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 4 1 q11EdgeS001G003082F00LogH5 q11EdgeS001G003082F00LogH4 q11EdgeS001G003082F00LogH5_exact hBridge32
theorem q11EdgeS001G003082F00LogH3_exact : hsum (q11EdgeS001G003082F00LogY ^ 2) 3 3 = q11EdgeS001G003082F00LogH3 := by
  have hBridge1 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt2 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge6 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge8 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F00LogH3 = N3.frac (1898196584438306626772545344376916505729599) (13280088534451894229468092243132972622460453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F00LogH4 = N3.frac (169291257055298120660) (1522742794146969921779) := rfl
  have hInt19 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1522742794146969921779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1897155504921699175638298891876138946065779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878519350713164161 : Int) * (169291257055298120660 : Int) * (1897155504921699175638298891876138946065779 : Int) = (148725645229635876320921785825365666260 : Int) * 1245880467938429936001 * 1522742794146969921779 := rfl
  have hBridge23 : ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH4) = N3.frac (148725645229635876320921785825365666260) (1897155504921699175638298891876138946065779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1897155504921699175638298891876138946065779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13280088534451894229468092243132972622460453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1897155504921699175638298891876138946065779 + (148725645229635876320921785825365666260 : Int) * 7) * (13280088534451894229468092243132972622460453 : Int) = (1898196584438306626772545344376916505729599 : Int) * 7 * 1897155504921699175638298891876138946065779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH4)) = N3.frac (1898196584438306626772545344376916505729599) (13280088534451894229468092243132972622460453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13280088534451894229468092243132972622460453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13280088534451894229468092243132972622460453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1898196584438306626772545344376916505729599 : Int) * 13280088534451894229468092243132972622460453 = (1898196584438306626772545344376916505729599 : Int) * 13280088534451894229468092243132972622460453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH4)) = q11EdgeS001G003082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 3 2 q11EdgeS001G003082F00LogH4 q11EdgeS001G003082F00LogH3 q11EdgeS001G003082F00LogH4_exact hBridge32
theorem q11EdgeS001G003082F00LogH2_exact : hsum (q11EdgeS001G003082F00LogY ^ 2) 2 4 = q11EdgeS001G003082F00LogH2 := by
  have hBridge1 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt2 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge6 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge8 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F00LogH2 = N3.frac (16553740929721137640254651509524201072373958194084080799761975648) (82727014587833521025588084554232742429820419512499995219717342265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F00LogH3 = N3.frac (1898196584438306626772545344376916505729599) (13280088534451894229468092243132972622460453) := rfl
  have hInt19 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13280088534451894229468092243132972622460453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16545402917566704205117616910846548485964083902499999043943468453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878519350713164161 : Int) * (1898196584438306626772545344376916505729599 : Int) * (16545402917566704205117616910846548485964083902499999043943468453 : Int) = (1667602430886687027406919735530517281974858316816351163701439 : Int) * 1245880467938429936001 * 13280088534451894229468092243132972622460453 := rfl
  have hBridge23 : ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH3) = N3.frac (1667602430886687027406919735530517281974858316816351163701439) (16545402917566704205117616910846548485964083902499999043943468453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16545402917566704205117616910846548485964083902499999043943468453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82727014587833521025588084554232742429820419512499995219717342265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16545402917566704205117616910846548485964083902499999043943468453 + (1667602430886687027406919735530517281974858316816351163701439 : Int) * 5) * (82727014587833521025588084554232742429820419512499995219717342265 : Int) = (16553740929721137640254651509524201072373958194084080799761975648 : Int) * 5 * 16545402917566704205117616910846548485964083902499999043943468453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH3)) = N3.frac (16553740929721137640254651509524201072373958194084080799761975648) (82727014587833521025588084554232742429820419512499995219717342265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82727014587833521025588084554232742429820419512499995219717342265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82727014587833521025588084554232742429820419512499995219717342265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16553740929721137640254651509524201072373958194084080799761975648 : Int) * 82727014587833521025588084554232742429820419512499995219717342265 = (16553740929721137640254651509524201072373958194084080799761975648 : Int) * 82727014587833521025588084554232742429820419512499995219717342265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH3)) = q11EdgeS001G003082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 2 3 q11EdgeS001G003082F00LogH3 q11EdgeS001G003082F00LogH2 q11EdgeS001G003082F00LogH3_exact hBridge32
theorem q11EdgeS001G003082F00LogH1_exact : hsum (q11EdgeS001G003082F00LogY ^ 2) 1 5 = q11EdgeS001G003082F00LogH1 := by
  have hBridge1 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt2 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge6 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge8 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F00LogH1 = N3.frac (34370533330346568110558668406483831460562904509891402094309138127204411643847295812083) (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F00LogH2 = N3.frac (16553740929721137640254651509524201072373958194084080799761975648) (82727014587833521025588084554232742429820419512499995219717342265) := rfl
  have hInt19 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82727014587833521025588084554232742429820419512499995219717342265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878519350713164161 : Int) * (16553740929721137640254651509524201072373958194084080799761975648 : Int) * (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 : Int) = (14542781733452544282532985367801448305508483076568794683287419648015247162708351328 : Int) * 1245880467938429936001 * 82727014587833521025588084554232742429820419512499995219717342265 := rfl
  have hBridge23 : ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH2) = N3.frac (14542781733452544282532985367801448305508483076568794683287419648015247162708351328) (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 + (14542781733452544282532985367801448305508483076568794683287419648015247162708351328 : Int) * 3) * (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 : Int) = (34370533330346568110558668406483831460562904509891402094309138127204411643847295812083 : Int) * 3 * 103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH2)) = N3.frac (34370533330346568110558668406483831460562904509891402094309138127204411643847295812083) (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34370533330346568110558668406483831460562904509891402094309138127204411643847295812083 : Int) * 103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 = (34370533330346568110558668406483831460562904509891402094309138127204411643847295812083 : Int) * 103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH2)) = q11EdgeS001G003082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 1 4 q11EdgeS001G003082F00LogH2 q11EdgeS001G003082F00LogH1 q11EdgeS001G003082F00LogH2_exact hBridge32
theorem q11EdgeS001G003082F00LogH0_exact : hsum (q11EdgeS001G003082F00LogY ^ 2) 0 6 = q11EdgeS001G003082F00LogH0 := by
  have hBridge1 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt2 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge6 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge8 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F00LogH0 = N3.frac (128440567922208195142326021784346160949361987065597516910064285414846316381229128148161635842729198233779628) (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F00LogH1 = N3.frac (34370533330346568110558668406483831460562904509891402094309138127204411643847295812083) (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265) := rfl
  have hInt19 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878519350713164161 : Int) * (34370533330346568110558668406483831460562904509891402094309138127204411643847295812083 : Int) * (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 : Int) = (30195178625041234856877875591125639395630522127779611521000920702273456401606003321571866835992986357363 : Int) * 1245880467938429936001 * 103067971645839346698828406263348090036772188080444499898877552122669189190053762382265 := rfl
  have hBridge23 : ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH1) = N3.frac (30195178625041234856877875591125639395630522127779611521000920702273456401606003321571866835992986357363) (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 + (30195178625041234856877875591125639395630522127779611521000920702273456401606003321571866835992986357363 : Int) * 1) * (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 : Int) = (128440567922208195142326021784346160949361987065597516910064285414846316381229128148161635842729198233779628 : Int) * 1 * 128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH1)) = N3.frac (128440567922208195142326021784346160949361987065597516910064285414846316381229128148161635842729198233779628) (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128440567922208195142326021784346160949361987065597516910064285414846316381229128148161635842729198233779628 : Int) * 128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 = (128440567922208195142326021784346160949361987065597516910064285414846316381229128148161635842729198233779628 : Int) * 128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082F00LogY ^ 2) * q11EdgeS001G003082F00LogH1)) = q11EdgeS001G003082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 0 5 q11EdgeS001G003082F00LogH1 q11EdgeS001G003082F00LogH0 q11EdgeS001G003082F00LogH1_exact hBridge32
theorem q11EdgeS001G003082F00LogP0_exact : (q11EdgeS001G003082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082F00LogP0 := by
  have hBridge1 : q11EdgeS001G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082F00LogP1_exact : (q11EdgeS001G003082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082F00LogP1 := by
  have hBridge1 : q11EdgeS001G003082F00LogP1 = N3.frac (878519350713164161) (1245880467938429936001) := rfl
  have hBridge2 : q11EdgeS001G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt4 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge8 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge10 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (878519350713164161 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 1 * 1245880467938429936001 := rfl
  have hBridge15 : (q11EdgeS001G003082F00LogP0 * (q11EdgeS001G003082F00LogY ^ 2)) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (878519350713164161 : Int) * 1245880467938429936001 = (878519350713164161 : Int) * 1245880467938429936001 := rfl
  have hBridge19 : (q11EdgeS001G003082F00LogP0 * (q11EdgeS001G003082F00LogY ^ 2)) = q11EdgeS001G003082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 0 q11EdgeS001G003082F00LogP0 q11EdgeS001G003082F00LogP1 q11EdgeS001G003082F00LogP0_exact hBridge19
theorem q11EdgeS001G003082F00LogP2_exact : (q11EdgeS001G003082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082F00LogP2 := by
  have hBridge1 : q11EdgeS001G003082F00LogP2 = N3.frac (771796249577479530838633820534833921) (1552218140390481143704062729716840955872001) := rfl
  have hBridge2 : q11EdgeS001G003082F00LogP1 = N3.frac (878519350713164161) (1245880467938429936001) := rfl
  have hBridge3 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt4 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge8 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge10 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge9.trans hBridge8
  have hInt11 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1552218140390481143704062729716840955872001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (878519350713164161 : Int) * (878519350713164161 : Int) * (1552218140390481143704062729716840955872001 : Int) = (771796249577479530838633820534833921 : Int) * 1245880467938429936001 * 1245880467938429936001 := rfl
  have hBridge15 : (q11EdgeS001G003082F00LogP1 * (q11EdgeS001G003082F00LogY ^ 2)) = N3.frac (771796249577479530838633820534833921) (1552218140390481143704062729716840955872001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1552218140390481143704062729716840955872001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1552218140390481143704062729716840955872001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (771796249577479530838633820534833921 : Int) * 1552218140390481143704062729716840955872001 = (771796249577479530838633820534833921 : Int) * 1552218140390481143704062729716840955872001 := rfl
  have hBridge19 : (q11EdgeS001G003082F00LogP1 * (q11EdgeS001G003082F00LogY ^ 2)) = q11EdgeS001G003082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 1 q11EdgeS001G003082F00LogP1 q11EdgeS001G003082F00LogP2 q11EdgeS001G003082F00LogP1_exact hBridge19
theorem q11EdgeS001G003082F00LogP3_exact : (q11EdgeS001G003082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082F00LogP3 := by
  have hBridge1 : q11EdgeS001G003082F00LogP3 = N3.frac (678037940061662516863531333009486863642820754544305281) (1933878263092212179818942236332713459398399417175324563577808001) := rfl
  have hBridge2 : q11EdgeS001G003082F00LogP2 = N3.frac (771796249577479530838633820534833921) (1552218140390481143704062729716840955872001) := rfl
  have hBridge3 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt4 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge8 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge10 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge9.trans hBridge8
  have hInt11 : (1552218140390481143704062729716840955872001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1933878263092212179818942236332713459398399417175324563577808001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (771796249577479530838633820534833921 : Int) * (878519350713164161 : Int) * (1933878263092212179818942236332713459398399417175324563577808001 : Int) = (678037940061662516863531333009486863642820754544305281 : Int) * 1552218140390481143704062729716840955872001 * 1245880467938429936001 := rfl
  have hBridge15 : (q11EdgeS001G003082F00LogP2 * (q11EdgeS001G003082F00LogY ^ 2)) = N3.frac (678037940061662516863531333009486863642820754544305281) (1933878263092212179818942236332713459398399417175324563577808001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1933878263092212179818942236332713459398399417175324563577808001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1933878263092212179818942236332713459398399417175324563577808001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (678037940061662516863531333009486863642820754544305281 : Int) * 1933878263092212179818942236332713459398399417175324563577808001 = (678037940061662516863531333009486863642820754544305281 : Int) * 1933878263092212179818942236332713459398399417175324563577808001 := rfl
  have hBridge19 : (q11EdgeS001G003082F00LogP2 * (q11EdgeS001G003082F00LogY ^ 2)) = q11EdgeS001G003082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 2 q11EdgeS001G003082F00LogP2 q11EdgeS001G003082F00LogP3 q11EdgeS001G003082F00LogP2_exact hBridge19
theorem q11EdgeS001G003082F00LogP4_exact : (q11EdgeS001G003082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082F00LogP4 := by
  have hBridge1 : q11EdgeS001G003082F00LogP4 = N3.frac (595669450861863072884557422484256617883951825599126288753663763052234241) (2409381155357283429323261445117228078781687513568832465168566153516942084962295744001) := rfl
  have hBridge2 : q11EdgeS001G003082F00LogP3 = N3.frac (678037940061662516863531333009486863642820754544305281) (1933878263092212179818942236332713459398399417175324563577808001) := rfl
  have hBridge3 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt4 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge8 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge10 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge9.trans hBridge8
  have hInt11 : (1933878263092212179818942236332713459398399417175324563577808001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2409381155357283429323261445117228078781687513568832465168566153516942084962295744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (678037940061662516863531333009486863642820754544305281 : Int) * (878519350713164161 : Int) * (2409381155357283429323261445117228078781687513568832465168566153516942084962295744001 : Int) = (595669450861863072884557422484256617883951825599126288753663763052234241 : Int) * 1933878263092212179818942236332713459398399417175324563577808001 * 1245880467938429936001 := rfl
  have hBridge15 : (q11EdgeS001G003082F00LogP3 * (q11EdgeS001G003082F00LogY ^ 2)) = N3.frac (595669450861863072884557422484256617883951825599126288753663763052234241) (2409381155357283429323261445117228078781687513568832465168566153516942084962295744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2409381155357283429323261445117228078781687513568832465168566153516942084962295744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2409381155357283429323261445117228078781687513568832465168566153516942084962295744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (595669450861863072884557422484256617883951825599126288753663763052234241 : Int) * 2409381155357283429323261445117228078781687513568832465168566153516942084962295744001 = (595669450861863072884557422484256617883951825599126288753663763052234241 : Int) * 2409381155357283429323261445117228078781687513568832465168566153516942084962295744001 := rfl
  have hBridge19 : (q11EdgeS001G003082F00LogP3 * (q11EdgeS001G003082F00LogY ^ 2)) = q11EdgeS001G003082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 3 q11EdgeS001G003082F00LogP3 q11EdgeS001G003082F00LogP4 q11EdgeS001G003082F00LogP3_exact hBridge19
theorem q11EdgeS001G003082F00LogP5_exact : (q11EdgeS001G003082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082F00LogP5 := by
  have hBridge1 : q11EdgeS001G003082F00LogP5 = N3.frac (523307139210830990736775317109141753238915139858563886831600221287253194704312781658236801) (3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001) := rfl
  have hBridge2 : q11EdgeS001G003082F00LogP4 = N3.frac (595669450861863072884557422484256617883951825599126288753663763052234241) (2409381155357283429323261445117228078781687513568832465168566153516942084962295744001) := rfl
  have hBridge3 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt4 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge8 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge10 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge9.trans hBridge8
  have hInt11 : (2409381155357283429323261445117228078781687513568832465168566153516942084962295744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595669450861863072884557422484256617883951825599126288753663763052234241 : Int) * (878519350713164161 : Int) * (3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001 : Int) = (523307139210830990736775317109141753238915139858563886831600221287253194704312781658236801 : Int) * 2409381155357283429323261445117228078781687513568832465168566153516942084962295744001 * 1245880467938429936001 := rfl
  have hBridge15 : (q11EdgeS001G003082F00LogP4 * (q11EdgeS001G003082F00LogY ^ 2)) = N3.frac (523307139210830990736775317109141753238915139858563886831600221287253194704312781658236801) (3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (523307139210830990736775317109141753238915139858563886831600221287253194704312781658236801 : Int) * 3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001 = (523307139210830990736775317109141753238915139858563886831600221287253194704312781658236801 : Int) * 3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001 := rfl
  have hBridge19 : (q11EdgeS001G003082F00LogP4 * (q11EdgeS001G003082F00LogY ^ 2)) = q11EdgeS001G003082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 4 q11EdgeS001G003082F00LogP4 q11EdgeS001G003082F00LogP5 q11EdgeS001G003082F00LogP4_exact hBridge19
theorem q11EdgeS001G003082F00LogP6_exact : (q11EdgeS001G003082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082F00LogP6 := by
  have hBridge1 : q11EdgeS001G003082F00LogP6 = N3.frac (459735448163062651822530358304358232984962147252404586060201358882290959998794571734956984573471986924488961) (3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001) := rfl
  have hBridge2 : q11EdgeS001G003082F00LogP5 = N3.frac (523307139210830990736775317109141753238915139858563886831600221287253194704312781658236801) (3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001) := rfl
  have hBridge3 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hInt4 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge8 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge10 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge9.trans hBridge8
  have hInt11 : (3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (523307139210830990736775317109141753238915139858563886831600221287253194704312781658236801 : Int) * (878519350713164161 : Int) * (3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001 : Int) = (459735448163062651822530358304358232984962147252404586060201358882290959998794571734956984573471986924488961 : Int) * 3001800921278567234200577390074793033219992750366825027758154702460510094346617400788469028007893109680001 * 1245880467938429936001 := rfl
  have hBridge15 : (q11EdgeS001G003082F00LogP5 * (q11EdgeS001G003082F00LogY ^ 2)) = N3.frac (459735448163062651822530358304358232984962147252404586060201358882290959998794571734956984573471986924488961) (3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (459735448163062651822530358304358232984962147252404586060201358882290959998794571734956984573471986924488961 : Int) * 3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001 = (459735448163062651822530358304358232984962147252404586060201358882290959998794571734956984573471986924488961 : Int) * 3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001 := rfl
  have hBridge19 : (q11EdgeS001G003082F00LogP5 * (q11EdgeS001G003082F00LogY ^ 2)) = q11EdgeS001G003082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00LogY ^ 2) 5 q11EdgeS001G003082F00LogP5 q11EdgeS001G003082F00LogP6 q11EdgeS001G003082F00LogP5_exact hBridge19
def q11EdgeS001G003082F00LogPositive : QI := ⟨((1172388880467 : Rat) / 549755813888), ((293097220117 : Rat) / 137438953472)⟩
theorem q11EdgeS001G003082F00LogPositive_exact : logPos q11EdgeS001G003082F00LogArgument q11EdgeS001G003082F00LogK = q11EdgeS001G003082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082F00LogArgument q11EdgeS001G003082F00LogK q11EdgeS001G003082F00LogDown q11EdgeS001G003082F00LogUp q11EdgeS001G003082F00LogY q11EdgeS001G003082F00LogH0 q11EdgeS001G003082F00LogP6 q11EdgeS001G003082F00LogPositive
    q11EdgeS001G003082F00LogDown_exact q11EdgeS001G003082F00LogUp_exact q11EdgeS001G003082F00LogY_exact q11EdgeS001G003082F00LogH0_exact q11EdgeS001G003082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F00LogDown = N3.frac (18117162815) (17179869184) := rfl
  have hBridge5 : q11EdgeS001G003082F00LogUp = N3.frac (1159498420161) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082F00LogY = N3.frac (937293631) (35297031999) := rfl
  have hBridge7 : q11EdgeS001G003082F00LogH0 = N3.frac (128440567922208195142326021784346160949361987065597516910064285414846316381229128148161635842729198233779628) (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265) := rfl
  have hBridge8 : q11EdgeS001G003082F00LogP6 = N3.frac (459735448163062651822530358304358232984962147252404586060201358882290959998794571734956984573471986924488961) (3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (18117162815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18117162814 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (35297031999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35297031998 rfl
  have hInt15 : (0 : Int) * 35297031999 ≤ (937293631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 937293631 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G003082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (937293631 : Int) * (128440567922208195142326021784346160949361987065597516910064285414846316381229128148161635842729198233779628 : Int) * (4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 : Int) = (120386526275508644762907318744034912157137903990088931809218054519901645187937029764954725633931395162258094381949268 : Int) * 35297031999 * 128410372743583153907469143908755035309966356543469737298543284494144042924827522144840063975893205247422265 := rfl
  have hBridge21 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0) = N3.frac (120386526275508644762907318744034912157137903990088931809218054519901645187937029764954725633931395162258094381949268) (4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (120386526275508644762907318744034912157137903990088931809218054519901645187937029764954725633931395162258094381949268 : Int) * (4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 : Int) = (240773052551017289525814637488069824314275807980177863618436109039803290375874059529909451267862790324516188763898536 : Int) * 1 * 4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) = N3.frac (240773052551017289525814637488069824314275807980177863618436109039803290375874059529909451267862790324516188763898536) (4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (132006845334232565400477901214564834021416991771237676737245671030063421679516985909006246859282530208179079450316771722990851402989415999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (937293631 : Int) * (459735448163062651822530358304358232984962147252404586060201358882290959998794571734956984573471986924488961 : Int) * (132006845334232565400477901214564834021416991771237676737245671030063421679516985909006246859282530208179079450316771722990851402989415999 : Int) = (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391 : Int) * 35297031999 * 3739885136460551429279902419099847727721606720331592850571041323832396531338651432232174600162265904066419673880319212019616001 := rfl
  have hBridge31 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) = N3.frac (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391) (132006845334232565400477901214564834021416991771237676737245671030063421679516985909006246859282530208179079450316771722990851402989415999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (35297031999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (937293631 : Int) * (937293631 : Int) * (1245880467938429936001 : Int) = (878519350713164161 : Int) * 35297031999 * 35297031999 := rfl
  have hBridge36 : (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) = N3.frac (878519350713164161) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G003082F00LogY ^ 2) = (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogY) := pow_two q11EdgeS001G003082F00LogY
  have hBridge38 : (q11EdgeS001G003082F00LogY ^ 2) = N3.frac (878519350713164161) (1245880467938429936001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1245880467938429936001 - (878519350713164161 : Int) * 1) * (1245880467938429936001 : Int) = (1245001948587716771840 : Int) * 1 * 1245880467938429936001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2)) = N3.frac (1245001948587716771840) (1245880467938429936001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (132006845334232565400477901214564834021416991771237676737245671030063421679516985909006246859282530208179079450316771722990851402989415999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1245880467938429936001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (131913762112336791834877014882916562161466148083960499366607178315425376070444268614473229580977278135687458107520907016016944888450908160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1245001948587716771840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391 : Int) * 1245880467938429936001 * (131913762112336791834877014882916562161466148083960499366607178315425376070444268614473229580977278135687458107520907016016944888450908160 : Int) = (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391 : Int) * 132006845334232565400477901214564834021416991771237676737245671030063421679516985909006246859282530208179079450316771722990851402989415999 * (1245001948587716771840 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))) = N3.frac (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391) (131913762112336791834877014882916562161466148083960499366607178315425376070444268614473229580977278135687458107520907016016944888450908160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (131913762112336791834877014882916562161466148083960499366607178315425376070444268614473229580977278135687458107520907016016944888450908160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (65956881056168395917438507441458281080733074041980249683303589157712688035222134307236614790488639067843729053760453508008472444225454080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391 : Int) * (65956881056168395917438507441458281080733074041980249683303589157712688035222134307236614790488639067843729053760453508008472444225454080 : Int) = (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391 : Int) * 1 * 131913762112336791834877014882916562161466148083960499366607178315425376070444268614473229580977278135687458107520907016016944888450908160 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2)))) = N3.frac (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391) (65956881056168395917438507441458281080733074041980249683303589157712688035222134307236614790488639067843729053760453508008472444225454080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G003082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G003082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G003082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G003082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1159498420161 : Int) * 17179869184 - (18117162815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge70 : (q11EdgeS001G003082F00LogUp - q11EdgeS001G003082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159498420160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18117162815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 17179869184 * (1159498420160 : Int) = (1 : Int) * 1099511627776 * (18117162815 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G003082F00LogUp - q11EdgeS001G003082F00LogDown) / q11EdgeS001G003082F00LogDown) = N3.frac (1) (1159498420160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (65956881056168395917438507441458281080733074041980249683303589157712688035222134307236614790488639067843729053760453508008472444225454080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((240773052551017289525814637488069824314275807980177863618436109039803290375874059529909451267862790324516188763898536 : Int) * 65956881056168395917438507441458281080733074041980249683303589157712688035222134307236614790488639067843729053760453508008472444225454080 - (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391 : Int) * 4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735) * (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 : Int) = (269786627634086330396219353162800228988242874892790388864874342531181753279937464433292088366500717117782908559876544920642603817316554509 : Int) * 4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 * 65956881056168395917438507441458281080733074041980249683303589157712688035222134307236614790488639067843729053760453508008472444225454080 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))))) = N3.frac (269786627634086330396219353162800228988242874892790388864874342531181753279937464433292088366500717117782908559876544920642603817316554509) (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G003082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((269786627634086330396219353162800228988242874892790388864874342531181753279937464433292088366500717117782908559876544920642603817316554509 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160) * (484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 : Int) = (1032886931092946924714218627219703176946024192804152844950596731483036727578689845942827566695833152009206343840753442558778234573410378988409307794409341 : Int) * 5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))))) + ((q11EdgeS001G003082F00LogK : Rat) * L2.lo)) = N3.frac (1032886931092946924714218627219703176946024192804152844950596731483036727578689845942827566695833152009206343840753442558778234573410378988409307794409341) (484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (65956881056168395917438507441458281080733074041980249683303589157712688035222134307236614790488639067843729053760453508008472444225454080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((240773052551017289525814637488069824314275807980177863618436109039803290375874059529909451267862790324516188763898536 : Int) * 65956881056168395917438507441458281080733074041980249683303589157712688035222134307236614790488639067843729053760453508008472444225454080 + (430907107508169273007228247142822931319219139395762967949418116257916595495745919764547801699680544901238781075107391 : Int) * 4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735) * (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 : Int) = (269786627634086330462579047719058297031356024952785120288034089998129250344147854337011244072845588761523270021627348835433376102883092723 : Int) * 4532505035733772005389280257652462417588257370528294351914806128876362811232866600702300850894309630224938399970057735 * 65956881056168395917438507441458281080733074041980249683303589157712688035222134307236614790488639067843729053760453508008472444225454080 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))))) = N3.frac (269786627634086330462579047719058297031356024952785120288034089998129250344147854337011244072845588761523270021627348835433376102883092723) (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159498420160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((269786627634086330462579047719058297031356024952785120288034089998129250344147854337011244072845588761523270021627348835433376102883092723 : Int) * 1159498420160 + (1 : Int) * 5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160) * (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 : Int) = (269786627638466396664501216697378438283865075411702518923045335157059761987031330724888295358173680138495677269847990634517718306870880499 : Int) * 5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 * 1159498420160 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))))) + ((q11EdgeS001G003082F00LogUp - q11EdgeS001G003082F00LogDown) / q11EdgeS001G003082F00LogDown)) = N3.frac (269786627638466396664501216697378438283865075411702518923045335157059761987031330724888295358173680138495677269847990634517718306870880499) (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G003082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((269786627638466396664501216697378438283865075411702518923045335157059761987031330724888295358173680138495677269847990634517718306870880499 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160) * (484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 : Int) = (1032886931093364640386093427239783086151704133575054428907107307037843956275888427198456899994307394796155923721141160887115619360109005578217767756740739 : Int) * 5078679841324966485642765072992287643216446701232479225614376365143876978712104341657219338867625208223967137139554920116652378205359964160 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))))) + ((q11EdgeS001G003082F00LogUp - q11EdgeS001G003082F00LogDown) / q11EdgeS001G003082F00LogDown)) + ((q11EdgeS001G003082F00LogK : Rat) * L2.hi)) = N3.frac (1032886931093364640386093427239783086151704133575054428907107307037843956275888427198456899994307394796155923721141160887115619360109005578217767756740739) (484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344777760934 : Int) * 484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 ≤ (1032886931092946924714218627219703176946024192804152844950596731483036727578689845942827566695833152009206343840753442558778234573410378988409307794409341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161467465938159471068605211432385188573133839594974671068576672338990057523060633922235880079785559529704570938990630747183473551242249980418875369455616 rfl
  have hInt114 : (1032886931092946924714218627219703176946024192804152844950596731483036727578689845942827566695833152009206343840753442558778234573410378988409307794409341 : Int) * 1099511627776 < ((2344777760934 : Int)+1) * 484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322873186654019492177050332180313141659147530685527574416192802181109294237050635233001254745694444611527646576912357697779254777973750019581124630544383 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))))) + ((q11EdgeS001G003082F00LogK : Rat) * L2.lo))) = N3.frac (2344777760934) 1099511627776 := root129_rdn_cert (2344777760934 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344777760936 : Int)-1) * 484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 < (1032886931093364640386093427239783086151704133575054428907107307037843956275888427198456899994307394796155923721141160887115619360109005578217767756740739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136410051676587379575488124151125720226121340434141746808537524567202593257759583066052689142264899312911910611915216840086220125921915219137934303166463 rfl
  have hInt118 : (1032886931093364640386093427239783086151704133575054428907107307037843956275888427198456899994307394796155923721141160887115619360109005578217767756740739 : Int) * 1099511627776 ≤ (2344777760936 : Int) * 484340652592178963245655543612698330232281370280502245484769474520099351760111269155237134825480004141232217515902988444962728329216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347930600915591583670167419461572610006160029846360498676231949952896758502351686089184445683215104828320306903987771604876508203294084780862065696833536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))))) + ((q11EdgeS001G003082F00LogUp - q11EdgeS001G003082F00LogDown) / q11EdgeS001G003082F00LogDown)) + ((q11EdgeS001G003082F00LogK : Rat) * L2.hi))) = N3.frac (2344777760936) 1099511627776 := root129_rup_cert (2344777760936 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G003082F00LogPositive.lo = N3.frac (1172388880467) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G003082F00LogPositive.hi = N3.frac (293097220117) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344777760934 : Int) * 549755813888 = (1172388880467 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))))) + ((q11EdgeS001G003082F00LogK : Rat) * L2.lo))) = q11EdgeS001G003082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344777760936 : Int) * 137438953472 = (293097220117 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G003082F00LogY * q11EdgeS001G003082F00LogP6) / ((1 : Rat) - (q11EdgeS001G003082F00LogY ^ 2))))) + ((q11EdgeS001G003082F00LogUp - q11EdgeS001G003082F00LogDown) / q11EdgeS001G003082F00LogDown)) + ((q11EdgeS001G003082F00LogK : Rat) * L2.hi))) = q11EdgeS001G003082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G003082F00LogValue : QI := ⟨((1172388880467 : Rat) / 549755813888), ((293097220117 : Rat) / 137438953472)⟩
theorem q11EdgeS001G003082F00LogValue_exact : logI q11EdgeS001G003082F00LogArgument = q11EdgeS001G003082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082F00LogArgument q11EdgeS001G003082F00LogK q11EdgeS001G003082F00LogPositive q11EdgeS001G003082F00LogValue q11EdgeS001G003082F00LogK_exact q11EdgeS001G003082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F00LogArgument = N3.frac (825709772659021954113592659398508536415721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (825709772659021954113592659398508536415721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825709772659021954113592659398508536415720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082F00LogPositive.lo = N3.frac (1172388880467) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G003082F00LogPositive.hi = N3.frac (293097220117) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G003082F00LogValue.lo = N3.frac (1172388880467) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G003082F00LogValue.hi = N3.frac (293097220117) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172388880467 : Int) * 549755813888 = (1172388880467 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G003082F00LogPositive.lo = q11EdgeS001G003082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (293097220117 : Int) * 137438953472 = (293097220117 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G003082F00LogPositive.hi = q11EdgeS001G003082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082F00AtanMagnitude : Rat := ((908371772880603446061 : Rat) / 23885034912500000000)
def q11EdgeS001G003082F00AtanReduced : Rat := ((23885034912500000000 : Rat) / 908371772880603446061)
def q11EdgeS001G003082F00AtanRatio : Rat := ((23885034912500000000 : Rat) / 908371772880603446061)
def q11EdgeS001G003082F00AtanDown : Rat := ((7227732741 : Rat) / 274877906944)
def q11EdgeS001G003082F00AtanUp : Rat := ((28910930965 : Rat) / 1099511627776)
def q11EdgeS001G003082F00AtanIndex : Nat := 0
theorem q11EdgeS001G003082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082F00AtanArgument = q11EdgeS001G003082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082F00AtanArgument = N3.frac (908371772880603446061) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (908371772880603446061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908371772880603446061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082F00AtanMagnitude = N3.frac (908371772880603446061) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908371772880603446061 : Int) * 23885034912500000000 = (908371772880603446061 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082F00AtanArgument = q11EdgeS001G003082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082F00AtanMagnitude = q11EdgeS001G003082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G003082F00AtanMagnitude = N3.frac (908371772880603446061) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (908371772880603446061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884486737968103446060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (908371772880603446061 : Int) = (23885034912500000000 : Int) * 1 * (908371772880603446061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082F00AtanMagnitude) = N3.frac (23885034912500000000) (908371772880603446061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082F00AtanReduced = N3.frac (23885034912500000000) (908371772880603446061) := rfl
  have hInt14 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 908371772880603446061 = (23885034912500000000 : Int) * 908371772880603446061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082F00AtanMagnitude) = q11EdgeS001G003082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082F00AtanIndex_exact : atIdx q11EdgeS001G003082F00AtanReduced = q11EdgeS001G003082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G003082F00AtanReduced = N3.frac (23885034912500000000) (908371772880603446061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908371772880603446061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908371772880603446060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 908371772880603446061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717291493580603446060 rfl
  have hBridge13 : q11EdgeS001G003082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082F00AtanIndex]
theorem q11EdgeS001G003082F00AtanRatio_exact : (q11EdgeS001G003082F00AtanReduced - (q11EdgeS001G003082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082F00AtanReduced * ((q11EdgeS001G003082F00AtanIndex : Rat) / 4)) = q11EdgeS001G003082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G003082F00AtanReduced = N3.frac (23885034912500000000) (908371772880603446061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 908371772880603446061) * (908371772880603446061 : Int) = (23885034912500000000 : Int) * 908371772880603446061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082F00AtanReduced - ((q11EdgeS001G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (908371772880603446061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908371772880603446061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082F00AtanReduced * ((q11EdgeS001G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082F00AtanReduced * ((q11EdgeS001G003082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (908371772880603446061 : Int) = (23885034912500000000 : Int) * 908371772880603446061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082F00AtanReduced - ((q11EdgeS001G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082F00AtanReduced * ((q11EdgeS001G003082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (908371772880603446061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082F00AtanRatio = N3.frac (23885034912500000000) (908371772880603446061) := rfl
  have hInt35 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908371772880603446061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 908371772880603446061 = (23885034912500000000 : Int) * 908371772880603446061 := rfl
  have hBridge38 : ((q11EdgeS001G003082F00AtanReduced - ((q11EdgeS001G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082F00AtanReduced * ((q11EdgeS001G003082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082F00AtanDown_exact : rdn q11EdgeS001G003082F00AtanRatio = q11EdgeS001G003082F00AtanDown := by
  have hBridge1 : q11EdgeS001G003082F00AtanRatio = N3.frac (23885034912500000000) (908371772880603446061) := rfl
  have hInt2 : 0 < (908371772880603446061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28910930964 : Int) * 908371772880603446061 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732051085869931267196 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((28910930964 : Int)+1) * 908371772880603446061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176320687010672178864 rfl
  have hBridge5 : (rdn q11EdgeS001G003082F00AtanRatio) = N3.frac (28910930964) 1099511627776 := root129_rdn_cert (28910930964 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28910930964 : Int) * 274877906944 = (7227732741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082F00AtanRatio) = q11EdgeS001G003082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082F00AtanUp_exact : rup q11EdgeS001G003082F00AtanRatio = q11EdgeS001G003082F00AtanUp := by
  have hBridge1 : q11EdgeS001G003082F00AtanRatio = N3.frac (23885034912500000000) (908371772880603446061) := rfl
  have hInt2 : 0 < (908371772880603446061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28910930965 : Int)-1) * 908371772880603446061 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732051085869931267195 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (28910930965 : Int) * 908371772880603446061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176320687010672178865 rfl
  have hBridge5 : (rup q11EdgeS001G003082F00AtanRatio) = N3.frac (28910930965) 1099511627776 := root129_rup_cert (28910930965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082F00AtanUp = N3.frac (28910930965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28910930965 : Int) * 1099511627776 = (28910930965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082F00AtanRatio) = q11EdgeS001G003082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082F00AtanH0 : Rat := ((947892359222821837301764626037978060957373429818796567542060064972819467227484747650566176532644301399442979221124597 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G003082F00AtanH1 : Rat := ((12542938770904630178376791232453838943185799590689266711520132693328947087677686701100945264969 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G003082F00AtanH2 : Rat := ((33198259999561692346358806738006081461184532841047280486101808523434437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G003082F00AtanH3 : Rat := ((62765147504808943007749179763525775287712634135 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G003082F00AtanH4 : Rat := ((830666339899879647252767 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G003082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082F00AtanP1 : Rat := ((52240120575323373081 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G003082F00AtanP2 : Rat := ((2729030197724324428109403053299515432561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G003082F00AtanP3 : Rat := ((142564866582817293638033288774601138456476192563809298290441 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G003082F00AtanP4 : Rat := ((7447605820091265282995278981352769993870191173839094414791287511808202939018721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G003082F00AtanP5 : Rat := ((389063826039047811128101315297382401362675384600457232711449277635513208423057599687748313926449401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G003082F00AtanP6 : Rat := ((20324741183776495079653734398942148837077073374476210974498054256026496246909854919082013557222160200103476725191974481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G003082F00AtanH6_exact : hsum (-q11EdgeS001G003082F00AtanDown ^ 2) 6 0 = q11EdgeS001G003082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge8 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (-52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082F00AtanH5_exact : hsum (-q11EdgeS001G003082F00AtanDown ^ 2) 5 1 = q11EdgeS001G003082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge8 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (-52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-52240120575323373081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH6)) = q11EdgeS001G003082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F00AtanDown ^ 2) 5 0 q11EdgeS001G003082F00AtanH6 q11EdgeS001G003082F00AtanH5 q11EdgeS001G003082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e0f5d03397050f8 : q11EdgeS001G003082F00AtanH4 = N3.frac (830666339899879647252767) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanH4_exact : hsum (-q11EdgeS001G003082F00AtanDown ^ 2) 4 2 = q11EdgeS001G003082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge8 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (-52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F00AtanH4 = N3.frac (830666339899879647252767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0e0f5d03397050f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52240120575323373081 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-52240120575323373081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH5) = N3.frac (-52240120575323373081) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-52240120575323373081 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830666339899879647252767 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH5)) = N3.frac (830666339899879647252767) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830666339899879647252767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830666339899879647252767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH5)) = q11EdgeS001G003082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F00AtanDown ^ 2) 4 1 q11EdgeS001G003082F00AtanH5 q11EdgeS001G003082F00AtanH4 q11EdgeS001G003082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_02af0f759a06bfbb : q11EdgeS001G003082F00AtanH3 = N3.frac (62765147504808943007749179763525775287712634135) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanH3_exact : hsum (-q11EdgeS001G003082F00AtanDown ^ 2) 3 3 = q11EdgeS001G003082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge8 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (-52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F00AtanH3 = N3.frac (62765147504808943007749179763525775287712634135) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_02af0f759a06bfbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F00AtanH4 = N3.frac (830666339899879647252767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0e0f5d03397050f8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52240120575323373081 : Int) * (830666339899879647252767 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-4821567750470251259343270321715816161173903 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH4) = N3.frac (-4821567750470251259343270321715816161173903) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-4821567750470251259343270321715816161173903 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62765147504808943007749179763525775287712634135 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH4)) = N3.frac (62765147504808943007749179763525775287712634135) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62765147504808943007749179763525775287712634135 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62765147504808943007749179763525775287712634135 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH4)) = q11EdgeS001G003082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F00AtanDown ^ 2) 3 2 q11EdgeS001G003082F00AtanH4 q11EdgeS001G003082F00AtanH3 q11EdgeS001G003082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d553849f409cc93 : q11EdgeS001G003082F00AtanH2 = N3.frac (33198259999561692346358806738006081461184532841047280486101808523434437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanH2_exact : hsum (-q11EdgeS001G003082F00AtanDown ^ 2) 2 4 = q11EdgeS001G003082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge8 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (-52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F00AtanH2 = N3.frac (33198259999561692346358806738006081461184532841047280486101808523434437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9d553849f409cc93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F00AtanH3 = N3.frac (62765147504808943007749179763525775287712634135) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_02af0f759a06bfbb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-52240120575323373081 : Int) * (62765147504808943007749179763525775287712634135 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-3278858873579176134191169840420705747285817504540962123567860719935 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH3) = N3.frac (-3278858873579176134191169840420705747285817504540962123567860719935) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-3278858873579176134191169840420705747285817504540962123567860719935 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33198259999561692346358806738006081461184532841047280486101808523434437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH3)) = N3.frac (33198259999561692346358806738006081461184532841047280486101808523434437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33198259999561692346358806738006081461184532841047280486101808523434437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33198259999561692346358806738006081461184532841047280486101808523434437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH3)) = q11EdgeS001G003082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F00AtanDown ^ 2) 2 3 q11EdgeS001G003082F00AtanH3 q11EdgeS001G003082F00AtanH2 q11EdgeS001G003082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee0cf7bd9177c48b : q11EdgeS001G003082F00AtanH1 = N3.frac (12542938770904630178376791232453838943185799590689266711520132693328947087677686701100945264969) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanH1_exact : hsum (-q11EdgeS001G003082F00AtanDown ^ 2) 1 5 = q11EdgeS001G003082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge8 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (-52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F00AtanH1 = N3.frac (12542938770904630178376791232453838943185799590689266711520132693328947087677686701100945264969) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ee0cf7bd9177c48b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F00AtanH2 = N3.frac (33198259999561692346358806738006081461184532841047280486101808523434437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9d553849f409cc93
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-52240120575323373081 : Int) * (33198259999561692346358806738006081461184532841047280486101808523434437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1734281105268037678944736049310176297081904764300197466164158231347239621489136329594190397 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH2) = N3.frac (-1734281105268037678944736049310176297081904764300197466164158231347239621489136329594190397) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1734281105268037678944736049310176297081904764300197466164158231347239621489136329594190397 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12542938770904630178376791232453838943185799590689266711520132693328947087677686701100945264969 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH2)) = N3.frac (12542938770904630178376791232453838943185799590689266711520132693328947087677686701100945264969) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12542938770904630178376791232453838943185799590689266711520132693328947087677686701100945264969 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12542938770904630178376791232453838943185799590689266711520132693328947087677686701100945264969 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH2)) = q11EdgeS001G003082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F00AtanDown ^ 2) 1 4 q11EdgeS001G003082F00AtanH2 q11EdgeS001G003082F00AtanH1 q11EdgeS001G003082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5f9582a1025308b9 : q11EdgeS001G003082F00AtanH0 = N3.frac (947892359222821837301764626037978060957373429818796567542060064972819467227484747650566176532644301399442979221124597) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanH0_exact : hsum (-q11EdgeS001G003082F00AtanDown ^ 2) 0 6 = q11EdgeS001G003082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge8 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (-52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F00AtanH0 = N3.frac (947892359222821837301764626037978060957373429818796567542060064972819467227484747650566176532644301399442979221124597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f9582a1025308b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F00AtanH1 = N3.frac (12542938770904630178376791232453838943185799590689266711520132693328947087677686701100945264969) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ee0cf7bd9177c48b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-52240120575323373081 : Int) * (12542938770904630178376791232453838943185799590689266711520132693328947087677686701100945264969 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-218414877920318743699776371727646227357796376778242905445745066843212899166882686589605225523981207466506795633163 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH1) = N3.frac (-218414877920318743699776371727646227357796376778242905445745066843212899166882686589605225523981207466506795633163) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-218414877920318743699776371727646227357796376778242905445745066843212899166882686589605225523981207466506795633163 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947892359222821837301764626037978060957373429818796567542060064972819467227484747650566176532644301399442979221124597 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH1)) = N3.frac (947892359222821837301764626037978060957373429818796567542060064972819467227484747650566176532644301399442979221124597) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947892359222821837301764626037978060957373429818796567542060064972819467227484747650566176532644301399442979221124597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947892359222821837301764626037978060957373429818796567542060064972819467227484747650566176532644301399442979221124597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082F00AtanDown ^ 2)) * q11EdgeS001G003082F00AtanH1)) = q11EdgeS001G003082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F00AtanDown ^ 2) 0 5 q11EdgeS001G003082F00AtanH1 q11EdgeS001G003082F00AtanH0 q11EdgeS001G003082F00AtanH1_exact hBridge33
theorem q11EdgeS001G003082F00AtanP0_exact : (q11EdgeS001G003082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8e9a7fd4262cf82 : q11EdgeS001G003082F00AtanP1 = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanP1_exact : (q11EdgeS001G003082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G003082F00AtanP1 = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8e9a7fd4262cf82
  have hBridge2 : q11EdgeS001G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge10 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (52240120575323373081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F00AtanP0 * (q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52240120575323373081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (52240120575323373081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F00AtanP0 * (q11EdgeS001G003082F00AtanDown ^ 2)) = q11EdgeS001G003082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00AtanDown ^ 2) 0 q11EdgeS001G003082F00AtanP0 q11EdgeS001G003082F00AtanP1 q11EdgeS001G003082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3511e31b1e788b0c : q11EdgeS001G003082F00AtanP2 = N3.frac (2729030197724324428109403053299515432561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanP2_exact : (q11EdgeS001G003082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G003082F00AtanP2 = N3.frac (2729030197724324428109403053299515432561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3511e31b1e788b0c
  have hBridge2 : q11EdgeS001G003082F00AtanP1 = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8e9a7fd4262cf82
  have hBridge3 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge10 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52240120575323373081 : Int) * (52240120575323373081 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2729030197724324428109403053299515432561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F00AtanP1 * (q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (2729030197724324428109403053299515432561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2729030197724324428109403053299515432561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2729030197724324428109403053299515432561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F00AtanP1 * (q11EdgeS001G003082F00AtanDown ^ 2)) = q11EdgeS001G003082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00AtanDown ^ 2) 1 q11EdgeS001G003082F00AtanP1 q11EdgeS001G003082F00AtanP2 q11EdgeS001G003082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3fec19a879d0d583 : q11EdgeS001G003082F00AtanP3 = N3.frac (142564866582817293638033288774601138456476192563809298290441) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanP3_exact : (q11EdgeS001G003082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G003082F00AtanP3 = N3.frac (142564866582817293638033288774601138456476192563809298290441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3fec19a879d0d583
  have hBridge2 : q11EdgeS001G003082F00AtanP2 = N3.frac (2729030197724324428109403053299515432561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3511e31b1e788b0c
  have hBridge3 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge10 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2729030197724324428109403053299515432561 : Int) * (52240120575323373081 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (142564866582817293638033288774601138456476192563809298290441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F00AtanP2 * (q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (142564866582817293638033288774601138456476192563809298290441) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142564866582817293638033288774601138456476192563809298290441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (142564866582817293638033288774601138456476192563809298290441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F00AtanP2 * (q11EdgeS001G003082F00AtanDown ^ 2)) = q11EdgeS001G003082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00AtanDown ^ 2) 2 q11EdgeS001G003082F00AtanP2 q11EdgeS001G003082F00AtanP3 q11EdgeS001G003082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d939ff39acadfa70 : q11EdgeS001G003082F00AtanP4 = N3.frac (7447605820091265282995278981352769993870191173839094414791287511808202939018721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanP4_exact : (q11EdgeS001G003082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G003082F00AtanP4 = N3.frac (7447605820091265282995278981352769993870191173839094414791287511808202939018721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d939ff39acadfa70
  have hBridge2 : q11EdgeS001G003082F00AtanP3 = N3.frac (142564866582817293638033288774601138456476192563809298290441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3fec19a879d0d583
  have hBridge3 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge10 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142564866582817293638033288774601138456476192563809298290441 : Int) * (52240120575323373081 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7447605820091265282995278981352769993870191173839094414791287511808202939018721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F00AtanP3 * (q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (7447605820091265282995278981352769993870191173839094414791287511808202939018721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7447605820091265282995278981352769993870191173839094414791287511808202939018721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7447605820091265282995278981352769993870191173839094414791287511808202939018721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F00AtanP3 * (q11EdgeS001G003082F00AtanDown ^ 2)) = q11EdgeS001G003082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00AtanDown ^ 2) 3 q11EdgeS001G003082F00AtanP3 q11EdgeS001G003082F00AtanP4 q11EdgeS001G003082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_70c4060fe2578968 : q11EdgeS001G003082F00AtanP5 = N3.frac (389063826039047811128101315297382401362675384600457232711449277635513208423057599687748313926449401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanP5_exact : (q11EdgeS001G003082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G003082F00AtanP5 = N3.frac (389063826039047811128101315297382401362675384600457232711449277635513208423057599687748313926449401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_70c4060fe2578968
  have hBridge2 : q11EdgeS001G003082F00AtanP4 = N3.frac (7447605820091265282995278981352769993870191173839094414791287511808202939018721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d939ff39acadfa70
  have hBridge3 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge10 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7447605820091265282995278981352769993870191173839094414791287511808202939018721 : Int) * (52240120575323373081 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (389063826039047811128101315297382401362675384600457232711449277635513208423057599687748313926449401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F00AtanP4 * (q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (389063826039047811128101315297382401362675384600457232711449277635513208423057599687748313926449401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389063826039047811128101315297382401362675384600457232711449277635513208423057599687748313926449401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (389063826039047811128101315297382401362675384600457232711449277635513208423057599687748313926449401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F00AtanP4 * (q11EdgeS001G003082F00AtanDown ^ 2)) = q11EdgeS001G003082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00AtanDown ^ 2) 4 q11EdgeS001G003082F00AtanP4 q11EdgeS001G003082F00AtanP5 q11EdgeS001G003082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d88553bebe407592 : q11EdgeS001G003082F00AtanP6 = N3.frac (20324741183776495079653734398942148837077073374476210974498054256026496246909854919082013557222160200103476725191974481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanP6_exact : (q11EdgeS001G003082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G003082F00AtanP6 = N3.frac (20324741183776495079653734398942148837077073374476210974498054256026496246909854919082013557222160200103476725191974481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d88553bebe407592
  have hBridge2 : q11EdgeS001G003082F00AtanP5 = N3.frac (389063826039047811128101315297382401362675384600457232711449277635513208423057599687748313926449401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_70c4060fe2578968
  have hBridge3 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7227732741 : Int) * (7227732741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52240120575323373081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F00AtanDown ^ 2) = (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanDown) := pow_two q11EdgeS001G003082F00AtanDown
  have hBridge10 : (q11EdgeS001G003082F00AtanDown ^ 2) = N3.frac (52240120575323373081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (389063826039047811128101315297382401362675384600457232711449277635513208423057599687748313926449401 : Int) * (52240120575323373081 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (20324741183776495079653734398942148837077073374476210974498054256026496246909854919082013557222160200103476725191974481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F00AtanP5 * (q11EdgeS001G003082F00AtanDown ^ 2)) = N3.frac (20324741183776495079653734398942148837077073374476210974498054256026496246909854919082013557222160200103476725191974481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20324741183776495079653734398942148837077073374476210974498054256026496246909854919082013557222160200103476725191974481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (20324741183776495079653734398942148837077073374476210974498054256026496246909854919082013557222160200103476725191974481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F00AtanP5 * (q11EdgeS001G003082F00AtanDown ^ 2)) = q11EdgeS001G003082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F00AtanDown ^ 2) 5 q11EdgeS001G003082F00AtanP5 q11EdgeS001G003082F00AtanP6 q11EdgeS001G003082F00AtanP5_exact hBridge19
def q11EdgeS001G003082F00AtanSeries : QI := ⟨((6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Rat) / (5005 * 2 ^ 494)), ((6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G003082F00AtanShifted : QI := ⟨((6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Rat) / (5005 * 2 ^ 494)), ((6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G003082F00AtanPositive : QI := ⟨((7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G003082F00AtanValue : QI := ⟨((849102277691 : Rat) / 549755813888), ((212275569423 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_ddb0ca86d5cec058 : q11EdgeS001G003082F00AtanSeries.lo = N3.frac (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_144d4891f4068c7d : q11EdgeS001G003082F00AtanSeries.hi = N3.frac (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanSeries_exact : atser q11EdgeS001G003082F00AtanRatio = q11EdgeS001G003082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082F00AtanRatio q11EdgeS001G003082F00AtanDown q11EdgeS001G003082F00AtanUp q11EdgeS001G003082F00AtanH0 q11EdgeS001G003082F00AtanP6 q11EdgeS001G003082F00AtanSeries
    q11EdgeS001G003082F00AtanDown_exact q11EdgeS001G003082F00AtanUp_exact q11EdgeS001G003082F00AtanH0_exact q11EdgeS001G003082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F00AtanDown = N3.frac (7227732741) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G003082F00AtanUp = N3.frac (28910930965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082F00AtanH0 = N3.frac (947892359222821837301764626037978060957373429818796567542060064972819467227484747650566176532644301399442979221124597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f9582a1025308b9
  have hBridge7 : q11EdgeS001G003082F00AtanP6 = N3.frac (20324741183776495079653734398942148837077073374476210974498054256026496246909854919082013557222160200103476725191974481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d88553bebe407592
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7227732741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7227732741 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7227732741 : Int) * (947892359222821837301764626037978060957373429818796567542060064972819467227484747650566176532644301399442979221124597 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (6851112639698522707875739284690315140621301744064781648442165426192634538362268005672119981312179072531826140079104928577330377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanH0) = N3.frac (6851112639698522707875739284690315140621301744064781648442165426192634538362268005672119981312179072531826140079104928577330377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7227732741 : Int) * (20324741183776495079653734398942148837077073374476210974498054256026496246909854919082013557222160200103476725191974481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (146901797306332471513438699058152124914637037969161063786003102787077103487303978474208975051740484289035010314601493466760182421 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanP6) = N3.frac (146901797306332471513438699058152124914637037969161063786003102787077103487303978474208975051740484289035010314601493466760182421) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (146901797306332471513438699058152124914637037969161063786003102787077103487303978474208975051740484289035010314601493466760182421 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (146901797306332471513438699058152124914637037969161063786003102787077103487303978474208975051740484289035010314601493466760182421 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanP6) / (13 : Rat)) = N3.frac (146901797306332471513438699058152124914637037969161063786003102787077103487303978474208975051740484289035010314601493466760182421) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6851112639698522707875739284690315140621301744064781648442165426192634538362268005672119981312179072531826140079104928577330377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (146901797306332471513438699058152124914637037969161063786003102787077103487303978474208975051740484289035010314601493466760182421 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanH0) - ((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanP6) / (13 : Rat))) = N3.frac (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6851112639698522707875739284690315140621301744064781648442165426192634538362268005672119981312179072531826140079104928577330377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (146901797306332471513438699058152124914637037969161063786003102787077103487303978474208975051740484289035010314601493466760182421 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6729520657615991775584962658840985616780087706166976184137347304197635939451136384483581036310319544879425076136435168341237077266312280433912976857621 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanH0) + ((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanP6) / (13 : Rat))) = N3.frac (6729520657615991775584962658840985616780087706166976184137347304197635939451136384483581036310319544879425076136435168341237077266312280433912976857621) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28910930965 : Int) * 274877906944 - (7227732741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G003082F00AtanUp - q11EdgeS001G003082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((6729520657615991775584962658840985616780087706166976184137347304197635939451136384483581036310319544879425076136435168341237077266312280433912976857621 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanH0) + ((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G003082F00AtanUp - q11EdgeS001G003082F00AtanDown)) = N3.frac (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082F00AtanSeries.lo = N3.frac (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddb0ca86d5cec058
  have hBridge52 : q11EdgeS001G003082F00AtanSeries.hi = N3.frac (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_144d4891f4068c7d
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanH0) - ((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanP6) / (13 : Rat))) = q11EdgeS001G003082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanH0) + ((q11EdgeS001G003082F00AtanDown * q11EdgeS001G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G003082F00AtanUp - q11EdgeS001G003082F00AtanDown)) = q11EdgeS001G003082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b52f5b390e089983 : q11EdgeS001G003082F00AtanShifted.lo = N3.frac (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de0abccef61a0411 : q11EdgeS001G003082F00AtanShifted.hi = N3.frac (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanShifted_exact : atanS q11EdgeS001G003082F00AtanReduced = q11EdgeS001G003082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082F00AtanReduced q11EdgeS001G003082F00AtanRatio q11EdgeS001G003082F00AtanIndex q11EdgeS001G003082F00AtanSeries q11EdgeS001G003082F00AtanShifted
    q11EdgeS001G003082F00AtanIndex_exact q11EdgeS001G003082F00AtanRatio_exact q11EdgeS001G003082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F00AtanSeries.lo = N3.frac (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddb0ca86d5cec058
  have hBridge5 : q11EdgeS001G003082F00AtanSeries.hi = N3.frac (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_144d4891f4068c7d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082F00AtanSeries.lo) = N3.frac (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082F00AtanSeries.hi) = N3.frac (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082F00AtanShifted.lo = N3.frac (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b52f5b390e089983
  have hBridge17 : q11EdgeS001G003082F00AtanShifted.hi = N3.frac (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de0abccef61a0411
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082F00AtanSeries.lo) = q11EdgeS001G003082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082F00AtanSeries.hi) = q11EdgeS001G003082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bc60847641e513d6 : q11EdgeS001G003082F00AtanPositive.lo = N3.frac (7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2d7cd6c7b5d3108 : q11EdgeS001G003082F00AtanPositive.hi = N3.frac (7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F00AtanPositive_exact : atanP q11EdgeS001G003082F00AtanMagnitude = q11EdgeS001G003082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082F00AtanMagnitude q11EdgeS001G003082F00AtanReduced q11EdgeS001G003082F00AtanShifted q11EdgeS001G003082F00AtanPositive
    q11EdgeS001G003082F00AtanReduced_exact q11EdgeS001G003082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F00AtanMagnitude = N3.frac (908371772880603446061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (908371772880603446061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884486737968103446060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082F00AtanShifted.lo = N3.frac (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b52f5b390e089983
  have hBridge24 : q11EdgeS001G003082F00AtanShifted.hi = N3.frac (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de0abccef61a0411
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6729520657848812755751331458021745018922773318611134584792709025267002880052678761252064659110165062244057821456858619262156259381982084027590823467541 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082F00AtanShifted.hi) = N3.frac (7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6729520657615991775471848274915109613714739907892199047953076784961381920335913995337531666625095481454284165346594995438680119324069130464507636393451 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082F00AtanShifted.lo) = N3.frac (7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082F00AtanPositive.lo = N3.frac (7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc60847641e513d6
  have hBridge46 : q11EdgeS001G003082F00AtanPositive.hi = N3.frac (7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a2d7cd6c7b5d3108
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082F00AtanShifted.hi) = q11EdgeS001G003082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082F00AtanShifted.lo) = q11EdgeS001G003082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082F00AtanValue_exact : atanI q11EdgeS001G003082F00AtanArgument = q11EdgeS001G003082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082F00AtanArgument q11EdgeS001G003082F00AtanMagnitude q11EdgeS001G003082F00AtanPositive q11EdgeS001G003082F00AtanValue
    q11EdgeS001G003082F00AtanMagnitude_exact q11EdgeS001G003082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F00AtanArgument = N3.frac (908371772880603446061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (908371772880603446061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908371772880603446061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082F00AtanPositive.lo = N3.frac (7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc60847641e513d6
  have hBridge10 : q11EdgeS001G003082F00AtanPositive.hi = N3.frac (7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a2d7cd6c7b5d3108
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1698204555382 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1270938160712542260362451441343603563373131889848730989658023101487213367953670934949517910476512006671976565947403934998570947413023904720791704365709442032894738432 rfl
  have hInt13 : (7541230184690291787267291524636528870741354449186035396590405797566717792979103775806058454293390725685960417152092866745501430471516293739979313660623160515720619007 : Int) * 1099511627776 < ((1698204555382 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3611671681266064339032827975879770611711784892663200450982627080676844617294118730269898353846230904470190243509671111123840652047862929016077774034290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G003082F00AtanPositive.lo) = N3.frac (1698204555382) 1099511627776 := root129_rdn_cert (1698204555382 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1698204555384 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1270938189927154300896717950495804268256690044093574242057480530645052016708799800497829108635475465049466211012279009712827085668622663761459175798469607343075098623 rfl
  have hInt17 : (7541230184694732495075965956580847170103535340952918097254794314285399676129053180851906305264037892029440571443338989897698854714608419336098176831307302020830747649 : Int) * 1099511627776 ≤ (1698204555384 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3611671652051452298498561466727569906828226738418357198583169651519005968538989864721587155687267446092700598444796036409584513792264169975410302601530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G003082F00AtanPositive.hi) = N3.frac (1698204555384) 1099511627776 := root129_rup_cert (1698204555384 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082F00AtanValue.lo = N3.frac (849102277691) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G003082F00AtanValue.hi = N3.frac (212275569423) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698204555382 : Int) * 549755813888 = (849102277691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082F00AtanPositive.lo) = q11EdgeS001G003082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698204555384 : Int) * 137438953472 = (212275569423 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082F00AtanPositive.hi) = q11EdgeS001G003082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082F00 : EV := ⟨⟨((341256050479 : Rat) / 1099511627776), ((341256050483 : Rat) / 1099511627776)⟩, ⟨((1172388880467 : Rat) / 1099511627776), ((293097220117 : Rat) / 274877906944)⟩, ⟨((849102277691 : Rat) / 549755813888), ((212275569423 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G003082F00AtU_exact : edge q11EdgeS001G003082F00U q11EdgeS001G003082Y = q11EdgeS001G003082F00 := by
  refine q11Edge082_exact q11EdgeS001G003082F00U q11EdgeS001G003082Y q11EdgeS001G003082F00LogArgument q11EdgeS001G003082F00AtanArgument q11EdgeS001G003082F00LogValue q11EdgeS001G003082F00AtanValue q11EdgeS001G003082F00
    q11EdgeS001G003082F00LogArgument_exact q11EdgeS001G003082F00AtanArgument_exact q11EdgeS001G003082F00LogValue_exact q11EdgeS001G003082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F00U = N3.frac (908371772880603446061) (312848121442548445000) := rfl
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
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (908371772880603446061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908371772880603446061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082F00LogValue.lo = N3.frac (1172388880467) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G003082F00LogValue.hi = N3.frac (293097220117) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172388880467 : Int) * (1099511627776 : Int) = (1172388880467 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.lo) = N3.frac (1172388880467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (293097220117 : Int) * (274877906944 : Int) = (293097220117 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.hi) = N3.frac (293097220117) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082F00AtanValue.lo = N3.frac (849102277691) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G003082F00AtanValue.hi = N3.frac (212275569423) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172388880467 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72877252691 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.lo) - (1 : Rat)) = N3.frac (72877252691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908371772880603446061 : Int) * (72877252691 : Int) * (343980147253960170027687608320000 : Int) = (66199639229591398311152885600151 : Int) * 312848121442548445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.lo) - (1 : Rat))) = N3.frac (66199639229591398311152885600151) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (849102277691 : Int) * (1074937960168625531336523776 : Int) = (126755234668330030543984375 : Int) * 62569624288509689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082F00AtanValue.lo) = N3.frac (126755234668330030543984375) (1074937960168625531336523776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((66199639229591398311152885600151 : Int) * 1074937960168625531336523776 + (126755234668330030543984375 : Int) * 343980147253960170027687608320000) * (343980147253960170027687608320000 : Int) = (106761314323457008085227885600151 : Int) * 343980147253960170027687608320000 * 1074937960168625531336523776 := rfl
  have hBridge57 : ((q11EdgeS001G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F00AtanValue.lo)) = N3.frac (106761314323457008085227885600151) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((293097220117 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18219313173 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.hi) - (1 : Rat)) = N3.frac (18219313173) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908371772880603446061 : Int) * (18219313173 : Int) * (85995036813490042506921902080000 : Int) = (16549909807624942521008372261553 : Int) * 312848121442548445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.hi) - (1 : Rat))) = N3.frac (16549909807624942521008372261553) (85995036813490042506921902080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268734490042156382834130944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (212275569423 : Int) * (268734490042156382834130944 : Int) = (31688808667119828003046875 : Int) * 62569624288509689 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082F00AtanValue.hi) = N3.frac (31688808667119828003046875) (268734490042156382834130944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268734490042156382834130944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((16549909807624942521008372261553 : Int) * 268734490042156382834130944 + (31688808667119828003046875 : Int) * 85995036813490042506921902080000) * (85995036813490042506921902080000 : Int) = (26690328581103287481983372261553 : Int) * 85995036813490042506921902080000 * 268734490042156382834130944 := rfl
  have hBridge77 : ((q11EdgeS001G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F00AtanValue.hi)) = N3.frac (26690328581103287481983372261553) (85995036813490042506921902080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343980147253960170027687608320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (341256050479 : Int) * 343980147253960170027687608320000 ≤ (106761314323457008085227885600151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218114123719720143636036296114176 rfl
  have hInt80 : (106761314323457008085227885600151 : Int) * 1099511627776 < ((341256050479 : Int)+1) * 343980147253960170027687608320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125866023534240026391651312205823 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F00AtanValue.lo))) = N3.frac (341256050479) 1099511627776 := root129_rdn_cert (341256050479 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85995036813490042506921902080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((341256050483 : Int)-1) * 85995036813490042506921902080000 < (26690328581103287481983372261553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59365688953955457621964649136127 rfl
  have hInt84 : (26690328581103287481983372261553 : Int) * 1099511627776 ≤ (341256050483 : Int) * 85995036813490042506921902080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26629347859534584884957252943872 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F00AtanValue.hi))) = N3.frac (341256050483) 1099511627776 := root129_rup_cert (341256050483 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082F00.g.lo = N3.frac (341256050479) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (341256050479 : Int) * 1099511627776 = (341256050479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F00AtanValue.lo))) = q11EdgeS001G003082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082F00.g.hi = N3.frac (341256050483) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (341256050483 : Int) * 1099511627776 = (341256050483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F00AtanValue.hi))) = q11EdgeS001G003082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082F00.l.lo = N3.frac (1172388880467) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172388880467 : Int) * 1099511627776 = (1172388880467 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.lo) = q11EdgeS001G003082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082F00.l.hi = N3.frac (293097220117) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (293097220117 : Int) * 274877906944 = (293097220117 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F00LogValue.hi) = q11EdgeS001G003082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082F00.a.lo = N3.frac (849102277691) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849102277691 : Int) * 549755813888 = (849102277691 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G003082F00AtanValue.lo = q11EdgeS001G003082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082F00.a.hi = N3.frac (212275569423) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212275569423 : Int) * 137438953472 = (212275569423 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G003082F00AtanValue.hi = q11EdgeS001G003082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082F00_exact : edge (q11EdgeS001G003082X + frequencyEdge 0) q11EdgeS001G003082Y = q11EdgeS001G003082F00 := by
  rw [q11EdgeS001G003082F00U_exact]
  exact q11EdgeS001G003082F00AtU_exact

end Li2Lean.P0.Q11Data
end
