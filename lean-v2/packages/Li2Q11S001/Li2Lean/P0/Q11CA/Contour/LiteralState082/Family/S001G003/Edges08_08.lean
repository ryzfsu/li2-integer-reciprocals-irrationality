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
def q11EdgeS001G003082P08U : Rat := ((360887560356143667311 : Rat) / 312848121442548445000)
def q11EdgeS001G003082P08LogArgument : Rat := ((130810326112580582220131664085728249970721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082P08AtanArgument : Rat := ((360887560356143667311 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082P08U_exact : q11EdgeS001G003082X - pinnedEdge 8 = q11EdgeS001G003082P08U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 32 - (40 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (360887560356143667311 : Int) * 312848121442548445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G003082X - pinnedEdge 8) = N3.frac (360887560356143667311) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082P08U = N3.frac (360887560356143667311) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (360887560356143667311 : Int) * 312848121442548445000 = (360887560356143667311 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X - pinnedEdge 8) = q11EdgeS001G003082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082P08LogArgument_exact : q11EdgeS001G003082P08U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082P08LogArgument := by
  have hBridge1 : q11EdgeS001G003082P08U = N3.frac (360887560356143667311) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (360887560356143667311 : Int) * (360887560356143667311 : Int) * (97873947090131540135292816171918025000000 : Int) = (130239831219809238337475414085728249970721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082P08U * q11EdgeS001G003082P08U) = N3.frac (130239831219809238337475414085728249970721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08U ^ 2) = (q11EdgeS001G003082P08U * q11EdgeS001G003082P08U) := pow_two q11EdgeS001G003082P08U
  have hBridge8 : (q11EdgeS001G003082P08U ^ 2) = N3.frac (130239831219809238337475414085728249970721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((130239831219809238337475414085728249970721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (130810326112580582220131664085728249970721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082P08U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (130810326112580582220131664085728249970721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082P08LogArgument = N3.frac (130810326112580582220131664085728249970721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130810326112580582220131664085728249970721 : Int) * 97873947090131540135292816171918025000000 = (130810326112580582220131664085728249970721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082P08U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082P08AtanArgument_exact : q11EdgeS001G003082P08U / q11EdgeS001G003082Y = q11EdgeS001G003082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G003082P08U = N3.frac (360887560356143667311) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (360887560356143667311 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (360887560356143667311 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082P08U / q11EdgeS001G003082Y) = N3.frac (360887560356143667311) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082P08AtanArgument = N3.frac (360887560356143667311) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (360887560356143667311 : Int) * 23885034912500000000 = (360887560356143667311 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082P08U / q11EdgeS001G003082Y) = q11EdgeS001G003082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082P08LogK : Int := 1
def q11EdgeS001G003082P08LogDown : Rat := ((183689683095 : Rat) / 274877906944)
def q11EdgeS001G003082P08LogUp : Rat := ((734758732381 : Rat) / 1099511627776)
def q11EdgeS001G003082P08LogY : Rat := ((-91188223849 : Rat) / 458567590039)
theorem q11EdgeS001G003082P08LogK_exact : logRed q11EdgeS001G003082P08LogArgument = q11EdgeS001G003082P08LogK := by
  have hBridge1 : q11EdgeS001G003082P08LogArgument = N3.frac (130810326112580582220131664085728249970721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10391743997362717279848768018197020540319 : Int) * 130810326112580582220131664085728249970721 + (13888756523956817242285935763067658739814 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082P08LogArgument.num = (130810326112580582220131664085728249970721 : Int) ∧ q11EdgeS001G003082P08LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (-10391743997362717279848768018197020540319) (13888756523956817242285935763067658739814) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 130810326112580582220131664085728249970721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (130810326112580582220131664085728249970721 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 130810326112580582220131664085728249970721 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130810326112580582220131664085728249970721 : Int) * 1 * (97873947090131540135292816171918025000000 : Int) = (130810326112580582220131664085728249970721 : Int) * 97873947090131540135292816171918025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082P08LogArgument / pow2z (0 : Int)) = N3.frac (130810326112580582220131664085728249970721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt41 : (4 : Int) * 97873947090131540135292816171918025000000 < (130810326112580582220131664085728249970721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935189977215586119223727569512649912162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G003082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G003082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130810326112580582220131664085728249970721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G003082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G003082P08LogDown_exact : rdn (q11EdgeS001G003082P08LogArgument / pow2z q11EdgeS001G003082P08LogK) = q11EdgeS001G003082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P08LogArgument = N3.frac (130810326112580582220131664085728249970721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195747894180263080270585632343836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130810326112580582220131664085728249970721 : Int) * 1 * (195747894180263080270585632343836050000000 : Int) = (130810326112580582220131664085728249970721 : Int) * 97873947090131540135292816171918025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P08LogArgument / pow2z q11EdgeS001G003082P08LogK) = N3.frac (130810326112580582220131664085728249970721) (195747894180263080270585632343836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195747894180263080270585632343836050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734758732380 : Int) * 195747894180263080270585632343836050000000 ≤ (130810326112580582220131664085728249970721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8394114297083314741002531148972050346496 rfl
  have hInt18 : (130810326112580582220131664085728249970721 : Int) * 1099511627776 < ((734758732380 : Int)+1) * 195747894180263080270585632343836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187353779883179765529583101194863999653503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082P08LogArgument / pow2z q11EdgeS001G003082P08LogK)) = N3.frac (734758732380) 1099511627776 := root129_rdn_cert (734758732380 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P08LogDown = N3.frac (183689683095) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734758732380 : Int) * 274877906944 = (183689683095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082P08LogArgument / pow2z q11EdgeS001G003082P08LogK)) = q11EdgeS001G003082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P08LogUp_exact : rup (q11EdgeS001G003082P08LogArgument / pow2z q11EdgeS001G003082P08LogK) = q11EdgeS001G003082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P08LogArgument = N3.frac (130810326112580582220131664085728249970721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195747894180263080270585632343836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130810326112580582220131664085728249970721 : Int) * 1 * (195747894180263080270585632343836050000000 : Int) = (130810326112580582220131664085728249970721 : Int) * 97873947090131540135292816171918025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P08LogArgument / pow2z q11EdgeS001G003082P08LogK) = N3.frac (130810326112580582220131664085728249970721) (195747894180263080270585632343836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195747894180263080270585632343836050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734758732381 : Int)-1) * 195747894180263080270585632343836050000000 < (130810326112580582220131664085728249970721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8394114297083314741002531148972050346495 rfl
  have hInt18 : (130810326112580582220131664085728249970721 : Int) * 1099511627776 ≤ (734758732381 : Int) * 195747894180263080270585632343836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187353779883179765529583101194863999653504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082P08LogArgument / pow2z q11EdgeS001G003082P08LogK)) = N3.frac (734758732381) 1099511627776 := root129_rup_cert (734758732381 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P08LogUp = N3.frac (734758732381) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734758732381 : Int) * 1099511627776 = (734758732381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082P08LogArgument / pow2z q11EdgeS001G003082P08LogK)) = q11EdgeS001G003082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P08LogY_exact : logCoordinate q11EdgeS001G003082P08LogDown = q11EdgeS001G003082P08LogY := by
  have hBridge1 : q11EdgeS001G003082P08LogDown = N3.frac (183689683095) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183689683095 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91188223849 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082P08LogDown - (1 : Rat)) = N3.frac (-91188223849) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183689683095 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458567590039 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082P08LogDown + (1 : Rat)) = N3.frac (458567590039) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91188223849 : Int) * 274877906944 * (458567590039 : Int) = (-91188223849 : Int) * 274877906944 * (458567590039 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082P08LogDown - (1 : Rat)) / (q11EdgeS001G003082P08LogDown + (1 : Rat))) = N3.frac (-91188223849) (458567590039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082P08LogDown = ((q11EdgeS001G003082P08LogDown - (1 : Rat)) / (q11EdgeS001G003082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082P08LogDown = N3.frac (-91188223849) (458567590039) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt23 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91188223849 : Int) * 458567590039 = (-91188223849 : Int) * 458567590039 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082P08LogDown = q11EdgeS001G003082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082P08LogH0 : Rat := ((1443982058257008754704054642429053805459878182047353702268151164327480751451631168867229608229736852263276958318373273388 : Rat) / 1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465)
def q11EdgeS001G003082P08LogH1 : Rat := ((2313586474630585679699717442170066843642256962834921089001164379440997337012136347638241531855523 : Rat) / 6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665)
def q11EdgeS001G003082P08LogH2 : Rat := ((6631757376758614501960266280502759046019156092453386987222501473778313568 : Rat) / 32219840137510997037905047035074903156392797224870012238439392935371031865)
def q11EdgeS001G003082P08LogH3 : Rat := ((4516722814923672368313552334029258677870812044239 : Rat) / 30644085319627169746172692835333176159032397334613)
def q11EdgeS001G003082P08LogH4 : Rat := ((2387964210494558083609940 : Rat) / 20818139228783460830130579)
def q11EdgeS001G003082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P08LogP1 : Rat := ((8315292168735332374801 : Rat) / 210284234634176372021521)
def q11EdgeS001G003082P08LogP2 : Rat := ((69144083851431147298659905418566478339789601 : Rat) / 44219459335681341625068820830206603404087153441)
def q11EdgeS001G003082P08LogP3 : Rat := ((574953258964184578105713408428290223382470648397833783114014244401 : Rat) / 9298655162340836085975482549805166856101817380914866446880055681203761)
def q11EdgeS001G003082P08LogP4 : Rat := ((4780904331653741560142531168379321394769111349984271925694830699069367218647528947739201 : Rat) / 1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481)
def q11EdgeS001G003082P08LogP5 : Rat := ((39754616348473185418840623885177178659165955376440521534976841399177607391892057789209487054389227291332274001 : Rat) / 411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601)
def q11EdgeS001G003082P08LogP6 : Rat := ((330571249993536693920122685837152806806519188080046919370556269974601222957374136487878241341450273707370209040872045892330959848801 : Rat) / 86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121)
theorem q11EdgeS001G003082P08LogH6_exact : hsum (q11EdgeS001G003082P08LogY ^ 2) 6 0 = q11EdgeS001G003082P08LogH6 := by
  have hBridge1 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt2 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge6 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge8 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082P08LogH5_exact : hsum (q11EdgeS001G003082P08LogY ^ 2) 5 1 = q11EdgeS001G003082P08LogH5 := by
  have hBridge1 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt2 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge6 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge8 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8315292168735332374801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210284234634176372021521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH6)) = q11EdgeS001G003082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 5 0 q11EdgeS001G003082P08LogH6 q11EdgeS001G003082P08LogH5 q11EdgeS001G003082P08LogH6_exact hBridge32
theorem q11EdgeS001G003082P08LogH4_exact : hsum (q11EdgeS001G003082P08LogY ^ 2) 4 2 = q11EdgeS001G003082P08LogH4 := by
  have hBridge1 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt2 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge6 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge8 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P08LogH4 = N3.frac (2387964210494558083609940) (20818139228783460830130579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2313126580975940092236731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8315292168735332374801 : Int) * (1 : Int) * (2313126580975940092236731 : Int) = (8315292168735332374801 : Int) * 210284234634176372021521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH5) = N3.frac (8315292168735332374801) (2313126580975940092236731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2313126580975940092236731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20818139228783460830130579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2313126580975940092236731 + (8315292168735332374801 : Int) * 9) * (20818139228783460830130579 : Int) = (2387964210494558083609940 : Int) * 9 * 2313126580975940092236731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH5)) = N3.frac (2387964210494558083609940) (20818139228783460830130579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20818139228783460830130579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20818139228783460830130579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2387964210494558083609940 : Int) * 20818139228783460830130579 = (2387964210494558083609940 : Int) * 20818139228783460830130579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH5)) = q11EdgeS001G003082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 4 1 q11EdgeS001G003082P08LogH5 q11EdgeS001G003082P08LogH4 q11EdgeS001G003082P08LogH5_exact hBridge32
theorem q11EdgeS001G003082P08LogH3_exact : hsum (q11EdgeS001G003082P08LogY ^ 2) 3 3 = q11EdgeS001G003082P08LogH3 := by
  have hBridge1 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt2 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge6 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge8 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P08LogH3 = N3.frac (4516722814923672368313552334029258677870812044239) (30644085319627169746172692835333176159032397334613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P08LogH4 = N3.frac (2387964210494558083609940) (20818139228783460830130579) := rfl
  have hInt19 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20818139228783460830130579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4377726474232452820881813262190453737004628190659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8315292168735332374801 : Int) * (2387964210494558083609940 : Int) * (4377726474232452820881813262190453737004628190659 : Int) = (19856620098745649633105581691257848695169121940 : Int) * 210284234634176372021521 * 20818139228783460830130579 := rfl
  have hBridge23 : ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH4) = N3.frac (19856620098745649633105581691257848695169121940) (4377726474232452820881813262190453737004628190659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4377726474232452820881813262190453737004628190659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30644085319627169746172692835333176159032397334613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4377726474232452820881813262190453737004628190659 + (19856620098745649633105581691257848695169121940 : Int) * 7) * (30644085319627169746172692835333176159032397334613 : Int) = (4516722814923672368313552334029258677870812044239 : Int) * 7 * 4377726474232452820881813262190453737004628190659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH4)) = N3.frac (4516722814923672368313552334029258677870812044239) (30644085319627169746172692835333176159032397334613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30644085319627169746172692835333176159032397334613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30644085319627169746172692835333176159032397334613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4516722814923672368313552334029258677870812044239 : Int) * 30644085319627169746172692835333176159032397334613 = (4516722814923672368313552334029258677870812044239 : Int) * 30644085319627169746172692835333176159032397334613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH4)) = q11EdgeS001G003082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 3 2 q11EdgeS001G003082P08LogH4 q11EdgeS001G003082P08LogH3 q11EdgeS001G003082P08LogH4_exact hBridge32
theorem q11EdgeS001G003082P08LogH2_exact : hsum (q11EdgeS001G003082P08LogY ^ 2) 2 4 = q11EdgeS001G003082P08LogH2 := by
  have hBridge1 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt2 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge6 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge8 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P08LogH2 = N3.frac (6631757376758614501960266280502759046019156092453386987222501473778313568) (32219840137510997037905047035074903156392797224870012238439392935371031865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P08LogH3 = N3.frac (4516722814923672368313552334029258677870812044239) (30644085319627169746172692835333176159032397334613) := rfl
  have hInt19 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30644085319627169746172692835333176159032397334613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6443968027502199407581009407014980631278559444974002447687878587074206373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8315292168735332374801 : Int) * (4516722814923672368313552334029258677870812044239 : Int) * (6443968027502199407581009407014980631278559444974002447687878587074206373 : Int) = (37557869851283018875851374697555682948119329495876907906924577340821439 : Int) * 210284234634176372021521 * 30644085319627169746172692835333176159032397334613 := rfl
  have hBridge23 : ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH3) = N3.frac (37557869851283018875851374697555682948119329495876907906924577340821439) (6443968027502199407581009407014980631278559444974002447687878587074206373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6443968027502199407581009407014980631278559444974002447687878587074206373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32219840137510997037905047035074903156392797224870012238439392935371031865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6443968027502199407581009407014980631278559444974002447687878587074206373 + (37557869851283018875851374697555682948119329495876907906924577340821439 : Int) * 5) * (32219840137510997037905047035074903156392797224870012238439392935371031865 : Int) = (6631757376758614501960266280502759046019156092453386987222501473778313568 : Int) * 5 * 6443968027502199407581009407014980631278559444974002447687878587074206373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH3)) = N3.frac (6631757376758614501960266280502759046019156092453386987222501473778313568) (32219840137510997037905047035074903156392797224870012238439392935371031865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32219840137510997037905047035074903156392797224870012238439392935371031865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32219840137510997037905047035074903156392797224870012238439392935371031865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6631757376758614501960266280502759046019156092453386987222501473778313568 : Int) * 32219840137510997037905047035074903156392797224870012238439392935371031865 = (6631757376758614501960266280502759046019156092453386987222501473778313568 : Int) * 32219840137510997037905047035074903156392797224870012238439392935371031865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH3)) = q11EdgeS001G003082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 2 3 q11EdgeS001G003082P08LogH3 q11EdgeS001G003082P08LogH2 q11EdgeS001G003082P08LogH3_exact hBridge32
theorem q11EdgeS001G003082P08LogH1_exact : hsum (q11EdgeS001G003082P08LogY ^ 2) 1 5 = q11EdgeS001G003082P08LogH1 := by
  have hBridge1 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt2 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge6 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge8 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P08LogH1 = N3.frac (2313586474630585679699717442170066843642256962834921089001164379440997337012136347638241531855523) (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P08LogH2 = N3.frac (6631757376758614501960266280502759046019156092453386987222501473778313568) (32219840137510997037905047035074903156392797224870012238439392935371031865) := rfl
  have hInt19 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32219840137510997037905047035074903156392797224870012238439392935371031865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8315292168735332374801 : Int) * (6631757376758614501960266280502759046019156092453386987222501473778313568 : Int) * (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 : Int) = (55145000179913678295637384934920003871538657247089084014726039145987460831935665170170279599968 : Int) * 210284234634176372021521 * 32219840137510997037905047035074903156392797224870012238439392935371031865 := rfl
  have hBridge23 : ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH2) = N3.frac (55145000179913678295637384934920003871538657247089084014726039145987460831935665170170279599968) (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 + (55145000179913678295637384934920003871538657247089084014726039145987460831935665170170279599968 : Int) * 3) * (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 : Int) = (2313586474630585679699717442170066843642256962834921089001164379440997337012136347638241531855523 : Int) * 3 * 6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH2)) = N3.frac (2313586474630585679699717442170066843642256962834921089001164379440997337012136347638241531855523) (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2313586474630585679699717442170066843642256962834921089001164379440997337012136347638241531855523 : Int) * 6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 = (2313586474630585679699717442170066843642256962834921089001164379440997337012136347638241531855523 : Int) * 6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH2)) = q11EdgeS001G003082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 1 4 q11EdgeS001G003082P08LogH2 q11EdgeS001G003082P08LogH1 q11EdgeS001G003082P08LogH2_exact hBridge32
theorem q11EdgeS001G003082P08LogH0_exact : hsum (q11EdgeS001G003082P08LogY ^ 2) 0 6 = q11EdgeS001G003082P08LogH0 := by
  have hBridge1 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt2 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge6 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge8 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P08LogH0 = N3.frac (1443982058257008754704054642429053805459878182047353702268151164327480751451631168867229608229736852263276958318373273388) (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P08LogH1 = N3.frac (2313586474630585679699717442170066843642256962834921089001164379440997337012136347638241531855523) (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665) := rfl
  have hInt19 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8315292168735332374801 : Int) * (2313586474630585679699717442170066843642256962834921089001164379440997337012136347638241531855523 : Int) * (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 : Int) = (19238147494187694832357599145732845712294536551957057569226293228954968658754391925149446261397791562706813819617875923 : Int) * 210284234634176372021521 * 6775324423352016004212240171705440519312154916763496014959315020885029628540602047404213756766665 := rfl
  have hBridge23 : ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH1) = N3.frac (19238147494187694832357599145732845712294536551957057569226293228954968658754391925149446261397791562706813819617875923) (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 + (19238147494187694832357599145732845712294536551957057569226293228954968658754391925149446261397791562706813819617875923 : Int) * 1) * (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 : Int) = (1443982058257008754704054642429053805459878182047353702268151164327480751451631168867229608229736852263276958318373273388 : Int) * 1 * 1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH1)) = N3.frac (1443982058257008754704054642429053805459878182047353702268151164327480751451631168867229608229736852263276958318373273388) (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1443982058257008754704054642429053805459878182047353702268151164327480751451631168867229608229736852263276958318373273388 : Int) * 1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 = (1443982058257008754704054642429053805459878182047353702268151164327480751451631168867229608229736852263276958318373273388 : Int) * 1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P08LogY ^ 2) * q11EdgeS001G003082P08LogH1)) = q11EdgeS001G003082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 0 5 q11EdgeS001G003082P08LogH1 q11EdgeS001G003082P08LogH0 q11EdgeS001G003082P08LogH1_exact hBridge32
theorem q11EdgeS001G003082P08LogP0_exact : (q11EdgeS001G003082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P08LogP0 := by
  have hBridge1 : q11EdgeS001G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082P08LogP1_exact : (q11EdgeS001G003082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P08LogP1 := by
  have hBridge1 : q11EdgeS001G003082P08LogP1 = N3.frac (8315292168735332374801) (210284234634176372021521) := rfl
  have hBridge2 : q11EdgeS001G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt4 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge8 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge10 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8315292168735332374801 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 1 * 210284234634176372021521 := rfl
  have hBridge15 : (q11EdgeS001G003082P08LogP0 * (q11EdgeS001G003082P08LogY ^ 2)) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8315292168735332374801 : Int) * 210284234634176372021521 = (8315292168735332374801 : Int) * 210284234634176372021521 := rfl
  have hBridge19 : (q11EdgeS001G003082P08LogP0 * (q11EdgeS001G003082P08LogY ^ 2)) = q11EdgeS001G003082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 0 q11EdgeS001G003082P08LogP0 q11EdgeS001G003082P08LogP1 q11EdgeS001G003082P08LogP0_exact hBridge19
theorem q11EdgeS001G003082P08LogP2_exact : (q11EdgeS001G003082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P08LogP2 := by
  have hBridge1 : q11EdgeS001G003082P08LogP2 = N3.frac (69144083851431147298659905418566478339789601) (44219459335681341625068820830206603404087153441) := rfl
  have hBridge2 : q11EdgeS001G003082P08LogP1 = N3.frac (8315292168735332374801) (210284234634176372021521) := rfl
  have hBridge3 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt4 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge8 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge10 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge9.trans hBridge8
  have hInt11 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44219459335681341625068820830206603404087153441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8315292168735332374801 : Int) * (8315292168735332374801 : Int) * (44219459335681341625068820830206603404087153441 : Int) = (69144083851431147298659905418566478339789601 : Int) * 210284234634176372021521 * 210284234634176372021521 := rfl
  have hBridge15 : (q11EdgeS001G003082P08LogP1 * (q11EdgeS001G003082P08LogY ^ 2)) = N3.frac (69144083851431147298659905418566478339789601) (44219459335681341625068820830206603404087153441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44219459335681341625068820830206603404087153441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44219459335681341625068820830206603404087153441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69144083851431147298659905418566478339789601 : Int) * 44219459335681341625068820830206603404087153441 = (69144083851431147298659905418566478339789601 : Int) * 44219459335681341625068820830206603404087153441 := rfl
  have hBridge19 : (q11EdgeS001G003082P08LogP1 * (q11EdgeS001G003082P08LogY ^ 2)) = q11EdgeS001G003082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 1 q11EdgeS001G003082P08LogP1 q11EdgeS001G003082P08LogP2 q11EdgeS001G003082P08LogP1_exact hBridge19
theorem q11EdgeS001G003082P08LogP3_exact : (q11EdgeS001G003082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P08LogP3 := by
  have hBridge1 : q11EdgeS001G003082P08LogP3 = N3.frac (574953258964184578105713408428290223382470648397833783114014244401) (9298655162340836085975482549805166856101817380914866446880055681203761) := rfl
  have hBridge2 : q11EdgeS001G003082P08LogP2 = N3.frac (69144083851431147298659905418566478339789601) (44219459335681341625068820830206603404087153441) := rfl
  have hBridge3 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt4 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge8 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge10 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge9.trans hBridge8
  have hInt11 : (44219459335681341625068820830206603404087153441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9298655162340836085975482549805166856101817380914866446880055681203761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69144083851431147298659905418566478339789601 : Int) * (8315292168735332374801 : Int) * (9298655162340836085975482549805166856101817380914866446880055681203761 : Int) = (574953258964184578105713408428290223382470648397833783114014244401 : Int) * 44219459335681341625068820830206603404087153441 * 210284234634176372021521 := rfl
  have hBridge15 : (q11EdgeS001G003082P08LogP2 * (q11EdgeS001G003082P08LogY ^ 2)) = N3.frac (574953258964184578105713408428290223382470648397833783114014244401) (9298655162340836085975482549805166856101817380914866446880055681203761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9298655162340836085975482549805166856101817380914866446880055681203761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9298655162340836085975482549805166856101817380914866446880055681203761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (574953258964184578105713408428290223382470648397833783114014244401 : Int) * 9298655162340836085975482549805166856101817380914866446880055681203761 = (574953258964184578105713408428290223382470648397833783114014244401 : Int) * 9298655162340836085975482549805166856101817380914866446880055681203761 := rfl
  have hBridge19 : (q11EdgeS001G003082P08LogP2 * (q11EdgeS001G003082P08LogY ^ 2)) = q11EdgeS001G003082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 2 q11EdgeS001G003082P08LogP2 q11EdgeS001G003082P08LogP3 q11EdgeS001G003082P08LogP2_exact hBridge19
theorem q11EdgeS001G003082P08LogP4_exact : (q11EdgeS001G003082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P08LogP4 := by
  have hBridge1 : q11EdgeS001G003082P08LogP4 = N3.frac (4780904331653741560142531168379321394769111349984271925694830699069367218647528947739201) (1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481) := rfl
  have hBridge2 : q11EdgeS001G003082P08LogP3 = N3.frac (574953258964184578105713408428290223382470648397833783114014244401) (9298655162340836085975482549805166856101817380914866446880055681203761) := rfl
  have hBridge3 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt4 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge8 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge10 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge9.trans hBridge8
  have hInt11 : (9298655162340836085975482549805166856101817380914866446880055681203761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (574953258964184578105713408428290223382470648397833783114014244401 : Int) * (8315292168735332374801 : Int) * (1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481 : Int) = (4780904331653741560142531168379321394769111349984271925694830699069367218647528947739201 : Int) * 9298655162340836085975482549805166856101817380914866446880055681203761 * 210284234634176372021521 := rfl
  have hBridge15 : (q11EdgeS001G003082P08LogP3 * (q11EdgeS001G003082P08LogY ^ 2)) = N3.frac (4780904331653741560142531168379321394769111349984271925694830699069367218647528947739201) (1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4780904331653741560142531168379321394769111349984271925694830699069367218647528947739201 : Int) * 1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481 = (4780904331653741560142531168379321394769111349984271925694830699069367218647528947739201 : Int) * 1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481 := rfl
  have hBridge19 : (q11EdgeS001G003082P08LogP3 * (q11EdgeS001G003082P08LogY ^ 2)) = q11EdgeS001G003082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 3 q11EdgeS001G003082P08LogP3 q11EdgeS001G003082P08LogP4 q11EdgeS001G003082P08LogP3_exact hBridge19
theorem q11EdgeS001G003082P08LogP5_exact : (q11EdgeS001G003082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P08LogP5 := by
  have hBridge1 : q11EdgeS001G003082P08LogP5 = N3.frac (39754616348473185418840623885177178659165955376440521534976841399177607391892057789209487054389227291332274001) (411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601) := rfl
  have hBridge2 : q11EdgeS001G003082P08LogP4 = N3.frac (4780904331653741560142531168379321394769111349984271925694830699069367218647528947739201) (1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481) := rfl
  have hBridge3 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt4 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge8 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge10 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge9.trans hBridge8
  have hInt11 : (1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4780904331653741560142531168379321394769111349984271925694830699069367218647528947739201 : Int) * (8315292168735332374801 : Int) * (411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601 : Int) = (39754616348473185418840623885177178659165955376440521534976841399177607391892057789209487054389227291332274001 : Int) * 1955360583939975758791411304965495099368587277565222515139773454800874351671169422050278140481 * 210284234634176372021521 := rfl
  have hBridge15 : (q11EdgeS001G003082P08LogP4 * (q11EdgeS001G003082P08LogY ^ 2)) = N3.frac (39754616348473185418840623885177178659165955376440521534976841399177607391892057789209487054389227291332274001) (411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39754616348473185418840623885177178659165955376440521534976841399177607391892057789209487054389227291332274001 : Int) * 411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601 = (39754616348473185418840623885177178659165955376440521534976841399177607391892057789209487054389227291332274001 : Int) * 411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601 := rfl
  have hBridge19 : (q11EdgeS001G003082P08LogP4 * (q11EdgeS001G003082P08LogY ^ 2)) = q11EdgeS001G003082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 4 q11EdgeS001G003082P08LogP4 q11EdgeS001G003082P08LogP5 q11EdgeS001G003082P08LogP4_exact hBridge19
theorem q11EdgeS001G003082P08LogP6_exact : (q11EdgeS001G003082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P08LogP6 := by
  have hBridge1 : q11EdgeS001G003082P08LogP6 = N3.frac (330571249993536693920122685837152806806519188080046919370556269974601222957374136487878241341450273707370209040872045892330959848801) (86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121) := rfl
  have hBridge2 : q11EdgeS001G003082P08LogP5 = N3.frac (39754616348473185418840623885177178659165955376440521534976841399177607391892057789209487054389227291332274001) (411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601) := rfl
  have hBridge3 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hInt4 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge8 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge10 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge9.trans hBridge8
  have hInt11 : (411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39754616348473185418840623885177178659165955376440521534976841399177607391892057789209487054389227291332274001 : Int) * (8315292168735332374801 : Int) * (86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121 : Int) = (330571249993536693920122685837152806806519188080046919370556269974601222957374136487878241341450273707370209040872045892330959848801 : Int) * 411181503827653985532957299648866077849230489320460792120901838700873241787266025091509426253488906407090950793291601 * 210284234634176372021521 := rfl
  have hBridge15 : (q11EdgeS001G003082P08LogP5 * (q11EdgeS001G003082P08LogY ^ 2)) = N3.frac (330571249993536693920122685837152806806519188080046919370556269974601222957374136487878241341450273707370209040872045892330959848801) (86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (330571249993536693920122685837152806806519188080046919370556269974601222957374136487878241341450273707370209040872045892330959848801 : Int) * 86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121 = (330571249993536693920122685837152806806519188080046919370556269974601222957374136487878241341450273707370209040872045892330959848801 : Int) * 86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121 := rfl
  have hBridge19 : (q11EdgeS001G003082P08LogP5 * (q11EdgeS001G003082P08LogY ^ 2)) = q11EdgeS001G003082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08LogY ^ 2) 5 q11EdgeS001G003082P08LogP5 q11EdgeS001G003082P08LogP6 q11EdgeS001G003082P08LogP5_exact hBridge19
def q11EdgeS001G003082P08LogPositive : QI := ⟨((159466560465 : Rat) / 549755813888), ((159466562207 : Rat) / 549755813888)⟩
theorem q11EdgeS001G003082P08LogPositive_exact : logPos q11EdgeS001G003082P08LogArgument q11EdgeS001G003082P08LogK = q11EdgeS001G003082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082P08LogArgument q11EdgeS001G003082P08LogK q11EdgeS001G003082P08LogDown q11EdgeS001G003082P08LogUp q11EdgeS001G003082P08LogY q11EdgeS001G003082P08LogH0 q11EdgeS001G003082P08LogP6 q11EdgeS001G003082P08LogPositive
    q11EdgeS001G003082P08LogDown_exact q11EdgeS001G003082P08LogUp_exact q11EdgeS001G003082P08LogY_exact q11EdgeS001G003082P08LogH0_exact q11EdgeS001G003082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P08LogDown = N3.frac (183689683095) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G003082P08LogUp = N3.frac (734758732381) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082P08LogY = N3.frac (-91188223849) (458567590039) := rfl
  have hBridge7 : q11EdgeS001G003082P08LogH0 = N3.frac (1443982058257008754704054642429053805459878182047353702268151164327480751451631168867229608229736852263276958318373273388) (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465) := rfl
  have hBridge8 : q11EdgeS001G003082P08LogP6 = N3.frac (330571249993536693920122685837152806806519188080046919370556269974601222957374136487878241341450273707370209040872045892330959848801) (86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183689683095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183689683094 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458567590039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458567590038 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91188223849 : Int) * 1 < (0 : Int) * 458567590039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91188223848 rfl
  have hBridge16 : q11EdgeS001G003082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082P08LogY) = N3.frac (91188223849) (458567590039) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91188223849) (458567590039))
  have hInt18 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91188223849 : Int) * (1443982058257008754704054642429053805459878182047353702268151164327480751451631168867229608229736852263276958318373273388 : Int) * (653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 : Int) = (-131674159162279873097106066481748211513540670052805262520507067396064298305610074722850453275733816702548341557419664663243818630412 : Int) * 458567590039 * 1424743910762821059871697043283320959747583645495396644698924871098525782792876776942080161968339060700570144498755397465 := rfl
  have hBridge22 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0) = N3.frac (-131674159162279873097106066481748211513540670052805262520507067396064298305610074722850453275733816702548341557419664663243818630412) (653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-131674159162279873097106066481748211513540670052805262520507067396064298305610074722850453275733816702548341557419664663243818630412 : Int) * (653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 : Int) = (-263348318324559746194212132963496423027081340105610525041014134792128596611220149445700906551467633405096683114839329326487637260824 : Int) * 1 * 653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) = N3.frac (-263348318324559746194212132963496423027081340105610525041014134792128596611220149445700906551467633405096683114839329326487637260824) (653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39650041091096070991821973690581047767912153806780520858240131382751358227308248491153615112796032706102658834120723373817231480284668134313509249649719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91188223849 : Int) * (330571249993536693920122685837152806806519188080046919370556269974601222957374136487878241341450273707370209040872045892330959848801 : Int) * (39650041091096070991821973690581047767912153806780520858240131382751358227308248491153615112796032706102658834120723373817231480284668134313509249649719 : Int) = (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049 : Int) * 458567590039 * 86464987828127880704619762471876560293999338146236079768604938416550034923014941219801496231392572582546334125796845657825827812274000545121 := rfl
  have hBridge32 : ((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) = N3.frac (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049) (39650041091096070991821973690581047767912153806780520858240131382751358227308248491153615112796032706102658834120723373817231480284668134313509249649719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458567590039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91188223849 : Int) * (-91188223849 : Int) * (210284234634176372021521 : Int) = (8315292168735332374801 : Int) * 458567590039 * 458567590039 := rfl
  have hBridge37 : (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) = N3.frac (8315292168735332374801) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082P08LogY ^ 2) = (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogY) := pow_two q11EdgeS001G003082P08LogY
  have hBridge39 : (q11EdgeS001G003082P08LogY ^ 2) = N3.frac (8315292168735332374801) (210284234634176372021521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210284234634176372021521 - (8315292168735332374801 : Int) * 1) * (210284234634176372021521 : Int) = (201968942465441039646720 : Int) * 1 * 210284234634176372021521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2)) = N3.frac (201968942465441039646720) (210284234634176372021521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39650041091096070991821973690581047767912153806780520858240131382751358227308248491153615112796032706102658834120723373817231480284668134313509249649719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210284234634176372021521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (38082155240079255666576890259455214161983469461013137647919990883823791001185888654090983241188840428327464300585212047938143525114792147729109829550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201968942465441039646720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049 : Int) * 210284234634176372021521 * (38082155240079255666576890259455214161983469461013137647919990883823791001185888654090983241188840428327464300585212047938143525114792147729109829550080 : Int) = (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049 : Int) * 39650041091096070991821973690581047767912153806780520858240131382751358227308248491153615112796032706102658834120723373817231480284668134313509249649719 * (201968942465441039646720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))) = N3.frac (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049) (38082155240079255666576890259455214161983469461013137647919990883823791001185888654090983241188840428327464300585212047938143525114792147729109829550080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38082155240079255666576890259455214161983469461013137647919990883823791001185888654090983241188840428327464300585212047938143525114792147729109829550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19041077620039627833288445129727607080991734730506568823959995441911895500592944327045491620594420214163732150292606023969071762557396073864554914775040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049 : Int) * (19041077620039627833288445129727607080991734730506568823959995441911895500592944327045491620594420214163732150292606023969071762557396073864554914775040 : Int) = (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049 : Int) * 1 * 38082155240079255666576890259455214161983469461013137647919990883823791001185888654090983241188840428327464300585212047938143525114792147729109829550080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2)))) = N3.frac (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049) (19041077620039627833288445129727607080991734730506568823959995441911895500592944327045491620594420214163732150292606023969071762557396073864554914775040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G003082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G003082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G003082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G003082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734758732381 : Int) * 274877906944 - (183689683095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G003082P08LogUp - q11EdgeS001G003082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734758732380 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183689683095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (734758732380 : Int) = (1 : Int) * 1099511627776 * (183689683095 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082P08LogUp - q11EdgeS001G003082P08LogDown) / q11EdgeS001G003082P08LogDown) = N3.frac (1) (734758732380) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19041077620039627833288445129727607080991734730506568823959995441911895500592944327045491620594420214163732150292606023969071762557396073864554914775040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (879697786045830805897926164993415447141818144549403479666951789416329572127394027909501712871462213894364425343518398307371115430151698612542437062606848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-263348318324559746194212132963496423027081340105610525041014134792128596611220149445700906551467633405096683114839329326487637260824 : Int) * 19041077620039627833288445129727607080991734730506568823959995441911895500592944327045491620594420214163732150292606023969071762557396073864554914775040 - (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049 : Int) * 653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135) * (879697786045830805897926164993415447141818144549403479666951789416329572127394027909501712871462213894364425343518398307371115430151698612542437062606848 : Int) = (-354587877073086675080271629337122217778228651689474987267855144769694622541375008454058602839056289249341195360991176294269465697776338498864093509890579 : Int) * 653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 * 19041077620039627833288445129727607080991734730506568823959995441911895500592944327045491620594420214163732150292606023969071762557396073864554914775040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))))) = N3.frac (-354587877073086675080271629337122217778228651689474987267855144769694622541375008454058602839056289249341195360991176294269465697776338498864093509890579) (879697786045830805897926164993415447141818144549403479666951789416329572127394027909501712871462213894364425343518398307371115430151698612542437062606848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (879697786045830805897926164993415447141818144549403479666951789416329572127394027909501712871462213894364425343518398307371115430151698612542437062606848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-354587877073086675080271629337122217778228651689474987267855144769694622541375008454058602839056289249341195360991176294269465697776338498864093509890579 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 879697786045830805897926164993415447141818144549403479666951789416329572127394027909501712871462213894364425343518398307371115430151698612542437062606848) * (419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 : Int) = (121675569090560411351149490035831047512254648969282710349626727449930121499673486155307136794391306436632502015348843322818471065397723516471064234366915539719238330833 : Int) * 879697786045830805897926164993415447141818144549403479666951789416329572127394027909501712871462213894364425343518398307371115430151698612542437062606848 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))))) + ((q11EdgeS001G003082P08LogK : Rat) * L2.lo)) = N3.frac (121675569090560411351149490035831047512254648969282710349626727449930121499673486155307136794391306436632502015348843322818471065397723516471064234366915539719238330833) (419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19041077620039627833288445129727607080991734730506568823959995441911895500592944327045491620594420214163732150292606023969071762557396073864554914775040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-263348318324559746194212132963496423027081340105610525041014134792128596611220149445700906551467633405096683114839329326487637260824 : Int) * 19041077620039627833288445129727607080991734730506568823959995441911895500592944327045491620594420214163732150292606023969071762557396073864554914775040 + (30144205142454363848383544801661392107891522555157051013985139326094413863546190543299719746500613601129993743132963710996476519085496782255049 : Int) * 653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135) * (4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240 : Int) = (-1772939371438810599587442048732413390523580104601491515856718155387338744051255837311952983190810923363422493082898772143918094008509540676820954147620257 : Int) * 653341381581246927546359843683554364395985958068394157627992722873969690741035478298219463761372025685089386156068256250468619851135 * 19041077620039627833288445129727607080991734730506568823959995441911895500592944327045491620594420214163732150292606023969071762557396073864554914775040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))))) = N3.frac (-1772939371438810599587442048732413390523580104601491515856718155387338744051255837311952983190810923363422493082898772143918094008509540676820954147620257) (4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734758732380 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1772939371438810599587442048732413390523580104601491515856718155387338744051255837311952983190810923363422493082898772143918094008509540676820954147620257 : Int) * 734758732380 + (1 : Int) * 4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240) * (4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240 : Int) = (-1772939371432824295871143569114894250144980556509504686025082997545739389003000496615573289570615573322066226419631079539380433608425252022026540892194209 : Int) * 4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240 * 734758732380 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))))) + ((q11EdgeS001G003082P08LogUp - q11EdgeS001G003082P08LogDown) / q11EdgeS001G003082P08LogDown)) = N3.frac (-1772939371432824295871143569114894250144980556509504686025082997545739389003000496615573289570615573322066226419631079539380433608425252022026540892194209) (4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1772939371432824295871143569114894250144980556509504686025082997545739389003000496615573289570615573322066226419631079539380433608425252022026540892194209 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240) * (419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 : Int) = (121675570419277555319217905343919921640181697915933914225159051003538132850515895728080247421117728085057342842306747471057484451854597645178070901924578932078276892207 : Int) * 4398488930229154029489630824967077235709090722747017398334758947081647860636970139547508564357311069471822126717591991536855577150758493062712185313034240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))))) + ((q11EdgeS001G003082P08LogUp - q11EdgeS001G003082P08LogDown) / q11EdgeS001G003082P08LogDown)) + ((q11EdgeS001G003082P08LogK : Rat) * L2.hi)) = N3.frac (121675570419277555319217905343919921640181697915933914225159051003538132850515895728080247421117728085057342842306747471057484451854597645178070901924578932078276892207) (419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318933120930 : Int) * 419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 ≤ (121675569090560411351149490035831047512254648969282710349626727449930121499673486155307136794391306436632502015348843322818471065397723516471064234366915539719238330833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361596435194279238392292605785881588516205517241837049224220165302198768595570899974125090974326356689104023180227948486544024321212535475551945597009319157085040017408 rfl
  have hInt115 : (121675569090560411351149490035831047512254648969282710349626727449930121499673486155307136794391306436632502015348843322818471065397723516471064234366915539719238330833 : Int) * 1099511627776 < ((318933120930 : Int)+1) * 419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57876157181395393631483527271433974276485782458615507227077494293447885594203626578791298906551240115688583814171312180957003467975705821474897026990680842914959982591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))))) + ((q11EdgeS001G003082P08LogK : Rat) * L2.lo))) = N3.frac (318933120930) 1099511627776 := root129_rdn_cert (318933120930 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318933124414 : Int)-1) * 419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 < (121675570419277555319217905343919921640181697915933914225159051003538132850515895728080247421117728085057342842306747471057484451854597645178070901924578932078276892207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278507008928178981509615699228018429484900017862167698285521151863924603824742511681230532764978609638640993947263456031916061057950729153870853080781968399765059141631 rfl
  have hInt119 : (121675570419277555319217905343919921640181697915933914225159051003538132850515895728080247421117728085057342842306747471057484451854597645178070901924578932078276892207 : Int) * 1099511627776 ≤ (318933124414 : Int) * 419472592375674632023776133057315562792691299700452556451297659595646654189774526552916389880877596804792606994399260667501027789188241297026842624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140965583447495650514160433829297133307791281838284858165776507731722050365032014871685857115898987166151613047135804635584966731237512143155989543218031600234940858368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))))) + ((q11EdgeS001G003082P08LogUp - q11EdgeS001G003082P08LogDown) / q11EdgeS001G003082P08LogDown)) + ((q11EdgeS001G003082P08LogK : Rat) * L2.hi))) = N3.frac (318933124414) 1099511627776 := root129_rup_cert (318933124414 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082P08LogPositive.lo = N3.frac (159466560465) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G003082P08LogPositive.hi = N3.frac (159466562207) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318933120930 : Int) * 549755813888 = (159466560465 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))))) + ((q11EdgeS001G003082P08LogK : Rat) * L2.lo))) = q11EdgeS001G003082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318933124414 : Int) * 549755813888 = (159466562207 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082P08LogY * q11EdgeS001G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P08LogY) * q11EdgeS001G003082P08LogP6) / ((1 : Rat) - (q11EdgeS001G003082P08LogY ^ 2))))) + ((q11EdgeS001G003082P08LogUp - q11EdgeS001G003082P08LogDown) / q11EdgeS001G003082P08LogDown)) + ((q11EdgeS001G003082P08LogK : Rat) * L2.hi))) = q11EdgeS001G003082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082P08LogValue : QI := ⟨((159466560465 : Rat) / 549755813888), ((159466562207 : Rat) / 549755813888)⟩
theorem q11EdgeS001G003082P08LogValue_exact : logI q11EdgeS001G003082P08LogArgument = q11EdgeS001G003082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082P08LogArgument q11EdgeS001G003082P08LogK q11EdgeS001G003082P08LogPositive q11EdgeS001G003082P08LogValue q11EdgeS001G003082P08LogK_exact q11EdgeS001G003082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P08LogArgument = N3.frac (130810326112580582220131664085728249970721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (130810326112580582220131664085728249970721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130810326112580582220131664085728249970720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P08LogPositive.lo = N3.frac (159466560465) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G003082P08LogPositive.hi = N3.frac (159466562207) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G003082P08LogValue.lo = N3.frac (159466560465) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G003082P08LogValue.hi = N3.frac (159466562207) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159466560465 : Int) * 549755813888 = (159466560465 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G003082P08LogPositive.lo = q11EdgeS001G003082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159466562207 : Int) * 549755813888 = (159466562207 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G003082P08LogPositive.hi = q11EdgeS001G003082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082P08AtanMagnitude : Rat := ((360887560356143667311 : Rat) / 23885034912500000000)
def q11EdgeS001G003082P08AtanReduced : Rat := ((23885034912500000000 : Rat) / 360887560356143667311)
def q11EdgeS001G003082P08AtanRatio : Rat := ((23885034912500000000 : Rat) / 360887560356143667311)
def q11EdgeS001G003082P08AtanDown : Rat := ((36385118941 : Rat) / 549755813888)
def q11EdgeS001G003082P08AtanUp : Rat := ((72770237883 : Rat) / 1099511627776)
def q11EdgeS001G003082P08AtanIndex : Nat := 0
theorem q11EdgeS001G003082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082P08AtanArgument = q11EdgeS001G003082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082P08AtanArgument = N3.frac (360887560356143667311) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (360887560356143667311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360887560356143667311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082P08AtanMagnitude = N3.frac (360887560356143667311) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360887560356143667311 : Int) * 23885034912500000000 = (360887560356143667311 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082P08AtanArgument = q11EdgeS001G003082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082P08AtanMagnitude = q11EdgeS001G003082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G003082P08AtanMagnitude = N3.frac (360887560356143667311) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (360887560356143667311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337002525443643667310 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (360887560356143667311 : Int) = (23885034912500000000 : Int) * 1 * (360887560356143667311 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082P08AtanMagnitude) = N3.frac (23885034912500000000) (360887560356143667311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082P08AtanReduced = N3.frac (23885034912500000000) (360887560356143667311) := rfl
  have hInt14 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 360887560356143667311 = (23885034912500000000 : Int) * 360887560356143667311 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082P08AtanMagnitude) = q11EdgeS001G003082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082P08AtanIndex_exact : atIdx q11EdgeS001G003082P08AtanReduced = q11EdgeS001G003082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G003082P08AtanReduced = N3.frac (23885034912500000000) (360887560356143667311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (360887560356143667311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360887560356143667310 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 360887560356143667311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169807281056143667310 rfl
  have hBridge13 : q11EdgeS001G003082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082P08AtanIndex]
theorem q11EdgeS001G003082P08AtanRatio_exact : (q11EdgeS001G003082P08AtanReduced - (q11EdgeS001G003082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082P08AtanReduced * ((q11EdgeS001G003082P08AtanIndex : Rat) / 4)) = q11EdgeS001G003082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G003082P08AtanReduced = N3.frac (23885034912500000000) (360887560356143667311) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 360887560356143667311) * (360887560356143667311 : Int) = (23885034912500000000 : Int) * 360887560356143667311 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082P08AtanReduced - ((q11EdgeS001G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (360887560356143667311) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 360887560356143667311 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082P08AtanReduced * ((q11EdgeS001G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082P08AtanReduced * ((q11EdgeS001G003082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (360887560356143667311 : Int) = (23885034912500000000 : Int) * 360887560356143667311 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P08AtanReduced - ((q11EdgeS001G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P08AtanReduced * ((q11EdgeS001G003082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (360887560356143667311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082P08AtanRatio = N3.frac (23885034912500000000) (360887560356143667311) := rfl
  have hInt35 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (360887560356143667311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 360887560356143667311 = (23885034912500000000 : Int) * 360887560356143667311 := rfl
  have hBridge38 : ((q11EdgeS001G003082P08AtanReduced - ((q11EdgeS001G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P08AtanReduced * ((q11EdgeS001G003082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082P08AtanDown_exact : rdn q11EdgeS001G003082P08AtanRatio = q11EdgeS001G003082P08AtanDown := by
  have hBridge1 : q11EdgeS001G003082P08AtanRatio = N3.frac (23885034912500000000) (360887560356143667311) := rfl
  have hInt2 : 0 < (360887560356143667311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72770237882 : Int) * 360887560356143667311 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358257419210662724698 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((72770237882 : Int)+1) * 360887560356143667311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2630141145480942612 rfl
  have hBridge5 : (rdn q11EdgeS001G003082P08AtanRatio) = N3.frac (72770237882) 1099511627776 := root129_rdn_cert (72770237882 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72770237882 : Int) * 549755813888 = (36385118941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082P08AtanRatio) = q11EdgeS001G003082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082P08AtanUp_exact : rup q11EdgeS001G003082P08AtanRatio = q11EdgeS001G003082P08AtanUp := by
  have hBridge1 : q11EdgeS001G003082P08AtanRatio = N3.frac (23885034912500000000) (360887560356143667311) := rfl
  have hInt2 : 0 < (360887560356143667311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72770237883 : Int)-1) * 360887560356143667311 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358257419210662724697 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (72770237883 : Int) * 360887560356143667311 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2630141145480942613 rfl
  have hBridge5 : (rup q11EdgeS001G003082P08AtanRatio) = N3.frac (72770237883) 1099511627776 := root129_rup_cert (72770237883 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P08AtanUp = N3.frac (72770237883) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72770237883 : Int) * 1099511627776 = (72770237883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082P08AtanRatio) = q11EdgeS001G003082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082P08AtanH0 : Rat := ((8725064155193172589808963359465363588085258646946289387021477110814646094640349452692044987029257593771415872146546637517 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G003082P08AtanH1 : Rat := ((9611723800098484792839211685143678360799980983513154117319519276040532568230535175035206479858203 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G003082P08AtanH2 : Rat := ((19071984712143227728848694726164380916174387521971248513353368324610067517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G003082P08AtanH3 : Rat := ((9012342770788652575980820917444053112038126023279 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G003082P08AtanH4 : Rat := ((3312631112017073777788655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G003082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P08AtanP1 : Rat := ((1323876880350716961481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G003082P08AtanP2 : Rat := ((1752649994327146553580095305630465237713361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G003082P08AtanP3 : Rat := ((2320292806836524559206478129665298939805531494188906338356047641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G003082P08AtanP4 : Rat := ((3071782002614946846445574299384660298824548412962674180513211719705174793371997916321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G003082P08AtanP5 : Rat := ((4066661174739353722727341347697264899587924288387095745880637411920526640815402837508965685802364418231401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G003082P08AtanP6 : Rat := ((5383758709457317470237997883873049169505854774423959923740732503630100092819835036584606423541224523050900864156467238661664881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G003082P08AtanH6_exact : hsum (-q11EdgeS001G003082P08AtanDown ^ 2) 6 0 = q11EdgeS001G003082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge8 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (-1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082P08AtanH5_exact : hsum (-q11EdgeS001G003082P08AtanDown ^ 2) 5 1 = q11EdgeS001G003082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge8 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (-1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1323876880350716961481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH6)) = q11EdgeS001G003082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P08AtanDown ^ 2) 5 0 q11EdgeS001G003082P08AtanH6 q11EdgeS001G003082P08AtanH5 q11EdgeS001G003082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f937758ddc8b594f : q11EdgeS001G003082P08AtanH4 = N3.frac (3312631112017073777788655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanH4_exact : hsum (-q11EdgeS001G003082P08AtanDown ^ 2) 4 2 = q11EdgeS001G003082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge8 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (-1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P08AtanH4 = N3.frac (3312631112017073777788655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f937758ddc8b594f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1323876880350716961481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1323876880350716961481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH5) = N3.frac (-1323876880350716961481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1323876880350716961481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312631112017073777788655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH5)) = N3.frac (3312631112017073777788655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312631112017073777788655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312631112017073777788655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH5)) = q11EdgeS001G003082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P08AtanDown ^ 2) 4 1 q11EdgeS001G003082P08AtanH5 q11EdgeS001G003082P08AtanH4 q11EdgeS001G003082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3b7ff7da2596b55 : q11EdgeS001G003082P08AtanH3 = N3.frac (9012342770788652575980820917444053112038126023279) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanH3_exact : hsum (-q11EdgeS001G003082P08AtanDown ^ 2) 3 3 = q11EdgeS001G003082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge8 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (-1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P08AtanH3 = N3.frac (9012342770788652575980820917444053112038126023279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3b7ff7da2596b55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P08AtanH4 = N3.frac (3312631112017073777788655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f937758ddc8b594f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1323876880350716961481 : Int) * (3312631112017073777788655 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4385515742329890057782712141135438868993798055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH4) = N3.frac (-4385515742329890057782712141135438868993798055) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4385515742329890057782712141135438868993798055 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9012342770788652575980820917444053112038126023279 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH4)) = N3.frac (9012342770788652575980820917444053112038126023279) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9012342770788652575980820917444053112038126023279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9012342770788652575980820917444053112038126023279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH4)) = q11EdgeS001G003082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P08AtanDown ^ 2) 3 2 q11EdgeS001G003082P08AtanH4 q11EdgeS001G003082P08AtanH3 q11EdgeS001G003082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5e9ad0e25d0706c1 : q11EdgeS001G003082P08AtanH2 = N3.frac (19071984712143227728848694726164380916174387521971248513353368324610067517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanH2_exact : hsum (-q11EdgeS001G003082P08AtanDown ^ 2) 2 4 = q11EdgeS001G003082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge8 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (-1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P08AtanH2 = N3.frac (19071984712143227728848694726164380916174387521971248513353368324610067517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5e9ad0e25d0706c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P08AtanH3 = N3.frac (9012342770788652575980820917444053112038126023279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3b7ff7da2596b55
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1323876880350716961481 : Int) * (9012342770788652575980820917444053112038126023279 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11931232232043017984089704813506727604017309777012603511429764752316199 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH3) = N3.frac (-11931232232043017984089704813506727604017309777012603511429764752316199) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11931232232043017984089704813506727604017309777012603511429764752316199 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19071984712143227728848694726164380916174387521971248513353368324610067517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH3)) = N3.frac (19071984712143227728848694726164380916174387521971248513353368324610067517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19071984712143227728848694726164380916174387521971248513353368324610067517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19071984712143227728848694726164380916174387521971248513353368324610067517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH3)) = q11EdgeS001G003082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P08AtanDown ^ 2) 2 3 q11EdgeS001G003082P08AtanH3 q11EdgeS001G003082P08AtanH2 q11EdgeS001G003082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a8653cce79a3fcb7 : q11EdgeS001G003082P08AtanH1 = N3.frac (9611723800098484792839211685143678360799980983513154117319519276040532568230535175035206479858203) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanH1_exact : hsum (-q11EdgeS001G003082P08AtanDown ^ 2) 1 5 = q11EdgeS001G003082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge8 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (-1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P08AtanH1 = N3.frac (9611723800098484792839211685143678360799980983513154117319519276040532568230535175035206479858203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a8653cce79a3fcb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P08AtanH2 = N3.frac (19071984712143227728848694726164380916174387521971248513353368324610067517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5e9ad0e25d0706c1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1323876880350716961481 : Int) * (19071984712143227728848694726164380916174387521971248513353368324610067517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-25248959622808742966452653238480593755189810713150372089984853001122835193839181513704498312677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH2) = N3.frac (-25248959622808742966452653238480593755189810713150372089984853001122835193839181513704498312677) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-25248959622808742966452653238480593755189810713150372089984853001122835193839181513704498312677 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9611723800098484792839211685143678360799980983513154117319519276040532568230535175035206479858203 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH2)) = N3.frac (9611723800098484792839211685143678360799980983513154117319519276040532568230535175035206479858203) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9611723800098484792839211685143678360799980983513154117319519276040532568230535175035206479858203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9611723800098484792839211685143678360799980983513154117319519276040532568230535175035206479858203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH2)) = q11EdgeS001G003082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P08AtanDown ^ 2) 1 4 q11EdgeS001G003082P08AtanH2 q11EdgeS001G003082P08AtanH1 q11EdgeS001G003082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aab900648a37d72d : q11EdgeS001G003082P08AtanH0 = N3.frac (8725064155193172589808963359465363588085258646946289387021477110814646094640349452692044987029257593771415872146546637517) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanH0_exact : hsum (-q11EdgeS001G003082P08AtanDown ^ 2) 0 6 = q11EdgeS001G003082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge8 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (-1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P08AtanH0 = N3.frac (8725064155193172589808963359465363588085258646946289387021477110814646094640349452692044987029257593771415872146546637517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aab900648a37d72d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P08AtanH1 = N3.frac (9611723800098484792839211685143678360799980983513154117319519276040532568230535175035206479858203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a8653cce79a3fcb7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1323876880350716961481 : Int) * (9611723800098484792839211685143678360799980983513154117319519276040532568230535175035206479858203 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12724738919267120306036573142484209329224333672128066062736434510885165406871972495182697654021298733861950983892878643 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH1) = N3.frac (-12724738919267120306036573142484209329224333672128066062736434510885165406871972495182697654021298733861950983892878643) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12724738919267120306036573142484209329224333672128066062736434510885165406871972495182697654021298733861950983892878643 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8725064155193172589808963359465363588085258646946289387021477110814646094640349452692044987029257593771415872146546637517 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH1)) = N3.frac (8725064155193172589808963359465363588085258646946289387021477110814646094640349452692044987029257593771415872146546637517) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8725064155193172589808963359465363588085258646946289387021477110814646094640349452692044987029257593771415872146546637517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8725064155193172589808963359465363588085258646946289387021477110814646094640349452692044987029257593771415872146546637517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P08AtanDown ^ 2)) * q11EdgeS001G003082P08AtanH1)) = q11EdgeS001G003082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P08AtanDown ^ 2) 0 5 q11EdgeS001G003082P08AtanH1 q11EdgeS001G003082P08AtanH0 q11EdgeS001G003082P08AtanH1_exact hBridge33
theorem q11EdgeS001G003082P08AtanP0_exact : (q11EdgeS001G003082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5eba762b6a20e688 : q11EdgeS001G003082P08AtanP1 = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanP1_exact : (q11EdgeS001G003082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G003082P08AtanP1 = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5eba762b6a20e688
  have hBridge2 : q11EdgeS001G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge10 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1323876880350716961481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P08AtanP0 * (q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1323876880350716961481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1323876880350716961481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P08AtanP0 * (q11EdgeS001G003082P08AtanDown ^ 2)) = q11EdgeS001G003082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08AtanDown ^ 2) 0 q11EdgeS001G003082P08AtanP0 q11EdgeS001G003082P08AtanP1 q11EdgeS001G003082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd0e4c684742e6a6 : q11EdgeS001G003082P08AtanP2 = N3.frac (1752649994327146553580095305630465237713361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanP2_exact : (q11EdgeS001G003082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G003082P08AtanP2 = N3.frac (1752649994327146553580095305630465237713361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd0e4c684742e6a6
  have hBridge2 : q11EdgeS001G003082P08AtanP1 = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5eba762b6a20e688
  have hBridge3 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge10 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1323876880350716961481 : Int) * (1323876880350716961481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1752649994327146553580095305630465237713361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P08AtanP1 * (q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (1752649994327146553580095305630465237713361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1752649994327146553580095305630465237713361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1752649994327146553580095305630465237713361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P08AtanP1 * (q11EdgeS001G003082P08AtanDown ^ 2)) = q11EdgeS001G003082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08AtanDown ^ 2) 1 q11EdgeS001G003082P08AtanP1 q11EdgeS001G003082P08AtanP2 q11EdgeS001G003082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_45cf2eac51d0a95d : q11EdgeS001G003082P08AtanP3 = N3.frac (2320292806836524559206478129665298939805531494188906338356047641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanP3_exact : (q11EdgeS001G003082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G003082P08AtanP3 = N3.frac (2320292806836524559206478129665298939805531494188906338356047641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_45cf2eac51d0a95d
  have hBridge2 : q11EdgeS001G003082P08AtanP2 = N3.frac (1752649994327146553580095305630465237713361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd0e4c684742e6a6
  have hBridge3 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge10 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1752649994327146553580095305630465237713361 : Int) * (1323876880350716961481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2320292806836524559206478129665298939805531494188906338356047641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P08AtanP2 * (q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (2320292806836524559206478129665298939805531494188906338356047641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2320292806836524559206478129665298939805531494188906338356047641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2320292806836524559206478129665298939805531494188906338356047641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P08AtanP2 * (q11EdgeS001G003082P08AtanDown ^ 2)) = q11EdgeS001G003082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08AtanDown ^ 2) 2 q11EdgeS001G003082P08AtanP2 q11EdgeS001G003082P08AtanP3 q11EdgeS001G003082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e96b7cdd8f118b5a : q11EdgeS001G003082P08AtanP4 = N3.frac (3071782002614946846445574299384660298824548412962674180513211719705174793371997916321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanP4_exact : (q11EdgeS001G003082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G003082P08AtanP4 = N3.frac (3071782002614946846445574299384660298824548412962674180513211719705174793371997916321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e96b7cdd8f118b5a
  have hBridge2 : q11EdgeS001G003082P08AtanP3 = N3.frac (2320292806836524559206478129665298939805531494188906338356047641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_45cf2eac51d0a95d
  have hBridge3 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge10 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2320292806836524559206478129665298939805531494188906338356047641 : Int) * (1323876880350716961481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3071782002614946846445574299384660298824548412962674180513211719705174793371997916321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P08AtanP3 * (q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (3071782002614946846445574299384660298824548412962674180513211719705174793371997916321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3071782002614946846445574299384660298824548412962674180513211719705174793371997916321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3071782002614946846445574299384660298824548412962674180513211719705174793371997916321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P08AtanP3 * (q11EdgeS001G003082P08AtanDown ^ 2)) = q11EdgeS001G003082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08AtanDown ^ 2) 3 q11EdgeS001G003082P08AtanP3 q11EdgeS001G003082P08AtanP4 q11EdgeS001G003082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_17203a98692822e2 : q11EdgeS001G003082P08AtanP5 = N3.frac (4066661174739353722727341347697264899587924288387095745880637411920526640815402837508965685802364418231401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanP5_exact : (q11EdgeS001G003082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G003082P08AtanP5 = N3.frac (4066661174739353722727341347697264899587924288387095745880637411920526640815402837508965685802364418231401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17203a98692822e2
  have hBridge2 : q11EdgeS001G003082P08AtanP4 = N3.frac (3071782002614946846445574299384660298824548412962674180513211719705174793371997916321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e96b7cdd8f118b5a
  have hBridge3 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge10 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3071782002614946846445574299384660298824548412962674180513211719705174793371997916321 : Int) * (1323876880350716961481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4066661174739353722727341347697264899587924288387095745880637411920526640815402837508965685802364418231401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P08AtanP4 * (q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (4066661174739353722727341347697264899587924288387095745880637411920526640815402837508965685802364418231401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4066661174739353722727341347697264899587924288387095745880637411920526640815402837508965685802364418231401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4066661174739353722727341347697264899587924288387095745880637411920526640815402837508965685802364418231401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P08AtanP4 * (q11EdgeS001G003082P08AtanDown ^ 2)) = q11EdgeS001G003082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08AtanDown ^ 2) 4 q11EdgeS001G003082P08AtanP4 q11EdgeS001G003082P08AtanP5 q11EdgeS001G003082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_68b994d3d1e1d65c : q11EdgeS001G003082P08AtanP6 = N3.frac (5383758709457317470237997883873049169505854774423959923740732503630100092819835036584606423541224523050900864156467238661664881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanP6_exact : (q11EdgeS001G003082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G003082P08AtanP6 = N3.frac (5383758709457317470237997883873049169505854774423959923740732503630100092819835036584606423541224523050900864156467238661664881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68b994d3d1e1d65c
  have hBridge2 : q11EdgeS001G003082P08AtanP5 = N3.frac (4066661174739353722727341347697264899587924288387095745880637411920526640815402837508965685802364418231401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17203a98692822e2
  have hBridge3 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36385118941 : Int) * (36385118941 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323876880350716961481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P08AtanDown ^ 2) = (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanDown) := pow_two q11EdgeS001G003082P08AtanDown
  have hBridge10 : (q11EdgeS001G003082P08AtanDown ^ 2) = N3.frac (1323876880350716961481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4066661174739353722727341347697264899587924288387095745880637411920526640815402837508965685802364418231401 : Int) * (1323876880350716961481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5383758709457317470237997883873049169505854774423959923740732503630100092819835036584606423541224523050900864156467238661664881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P08AtanP5 * (q11EdgeS001G003082P08AtanDown ^ 2)) = N3.frac (5383758709457317470237997883873049169505854774423959923740732503630100092819835036584606423541224523050900864156467238661664881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5383758709457317470237997883873049169505854774423959923740732503630100092819835036584606423541224523050900864156467238661664881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5383758709457317470237997883873049169505854774423959923740732503630100092819835036584606423541224523050900864156467238661664881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P08AtanP5 * (q11EdgeS001G003082P08AtanDown ^ 2)) = q11EdgeS001G003082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P08AtanDown ^ 2) 5 q11EdgeS001G003082P08AtanP5 q11EdgeS001G003082P08AtanP6 q11EdgeS001G003082P08AtanP5_exact hBridge19
def q11EdgeS001G003082P08AtanSeries : QI := ⟨((1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Rat) / (45045 * 2 ^ 507)), ((1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G003082P08AtanShifted : QI := ⟨((1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Rat) / (45045 * 2 ^ 507)), ((1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G003082P08AtanPositive : QI := ⟨((541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471 : Rat) / (859165191650390625 * 2 ^ 507)), ((541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G003082P08AtanValue : QI := ⟨((1654444562735 : Rat) / 1099511627776), ((1654444562737 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_151379deba2d095b : q11EdgeS001G003082P08AtanSeries.lo = N3.frac (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01f22154f8e77d00 : q11EdgeS001G003082P08AtanSeries.hi = N3.frac (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanSeries_exact : atser q11EdgeS001G003082P08AtanRatio = q11EdgeS001G003082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082P08AtanRatio q11EdgeS001G003082P08AtanDown q11EdgeS001G003082P08AtanUp q11EdgeS001G003082P08AtanH0 q11EdgeS001G003082P08AtanP6 q11EdgeS001G003082P08AtanSeries
    q11EdgeS001G003082P08AtanDown_exact q11EdgeS001G003082P08AtanUp_exact q11EdgeS001G003082P08AtanH0_exact q11EdgeS001G003082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P08AtanDown = N3.frac (36385118941) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G003082P08AtanUp = N3.frac (72770237883) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082P08AtanH0 = N3.frac (8725064155193172589808963359465363588085258646946289387021477110814646094640349452692044987029257593771415872146546637517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aab900648a37d72d
  have hBridge7 : q11EdgeS001G003082P08AtanP6 = N3.frac (5383758709457317470237997883873049169505854774423959923740732503630100092819835036584606423541224523050900864156467238661664881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68b994d3d1e1d65c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (36385118941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36385118941 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (36385118941 : Int) * (8725064155193172589808963359465363588085258646946289387021477110814646094640349452692044987029257593771415872146546637517 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (317462497054559267511340136302058192322292666317889465785382426398499935558310257454004309497582339796300427274027348388459657909497 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanH0) = N3.frac (317462497054559267511340136302058192322292666317889465785382426398499935558310257454004309497582339796300427274027348388459657909497) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36385118941 : Int) * (5383758709457317470237997883873049169505854774423959923740732503630100092819835036584606423541224523050900864156467238661664881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (195888700993249157717406780582427199776811796163288506585523841791045906144984837890129991130220076687993024139532744113074510352267611021 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanP6) = N3.frac (195888700993249157717406780582427199776811796163288506585523841791045906144984837890129991130220076687993024139532744113074510352267611021) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (195888700993249157717406780582427199776811796163288506585523841791045906144984837890129991130220076687993024139532744113074510352267611021 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (195888700993249157717406780582427199776811796163288506585523841791045906144984837890129991130220076687993024139532744113074510352267611021 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanP6) / (13 : Rat)) = N3.frac (195888700993249157717406780582427199776811796163288506585523841791045906144984837890129991130220076687993024139532744113074510352267611021) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((317462497054559267511340136302058192322292666317889465785382426398499935558310257454004309497582339796300427274027348388459657909497 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (195888700993249157717406780582427199776811796163288506585523841791045906144984837890129991130220076687993024139532744113074510352267611021 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanH0) - ((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanP6) / (13 : Rat))) = N3.frac (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((317462497054559267511340136302058192322292666317889465785382426398499935558310257454004309497582339796300427274027348388459657909497 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (195888700993249157717406780582427199776811796163288506585523841791045906144984837890129991130220076687993024139532744113074510352267611021 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1247312980707917732610574754819334342248904145620638916421568423549406536036636618653129386930768244786529915904246475369951582065964803971686305167740786549 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanH0) + ((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanP6) / (13 : Rat))) = N3.frac (1247312980707917732610574754819334342248904145620638916421568423549406536036636618653129386930768244786529915904246475369951582065964803971686305167740786549) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((72770237883 : Int) * 549755813888 - (36385118941 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G003082P08AtanUp - q11EdgeS001G003082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1247312980707917732610574754819334342248904145620638916421568423549406536036636618653129386930768244786529915904246475369951582065964803971686305167740786549 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanH0) + ((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P08AtanUp - q11EdgeS001G003082P08AtanDown)) = N3.frac (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082P08AtanSeries.lo = N3.frac (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_151379deba2d095b
  have hBridge52 : q11EdgeS001G003082P08AtanSeries.hi = N3.frac (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01f22154f8e77d00
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanH0) - ((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanP6) / (13 : Rat))) = q11EdgeS001G003082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanH0) + ((q11EdgeS001G003082P08AtanDown * q11EdgeS001G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P08AtanUp - q11EdgeS001G003082P08AtanDown)) = q11EdgeS001G003082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_56cefea30087f584 : q11EdgeS001G003082P08AtanShifted.lo = N3.frac (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af233acb7808c558 : q11EdgeS001G003082P08AtanShifted.hi = N3.frac (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanShifted_exact : atanS q11EdgeS001G003082P08AtanReduced = q11EdgeS001G003082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082P08AtanReduced q11EdgeS001G003082P08AtanRatio q11EdgeS001G003082P08AtanIndex q11EdgeS001G003082P08AtanSeries q11EdgeS001G003082P08AtanShifted
    q11EdgeS001G003082P08AtanIndex_exact q11EdgeS001G003082P08AtanRatio_exact q11EdgeS001G003082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P08AtanSeries.lo = N3.frac (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_151379deba2d095b
  have hBridge5 : q11EdgeS001G003082P08AtanSeries.hi = N3.frac (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01f22154f8e77d00
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082P08AtanSeries.lo) = N3.frac (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082P08AtanSeries.hi) = N3.frac (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082P08AtanShifted.lo = N3.frac (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56cefea30087f584
  have hBridge17 : q11EdgeS001G003082P08AtanShifted.hi = N3.frac (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af233acb7808c558
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082P08AtanSeries.lo) = q11EdgeS001G003082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082P08AtanSeries.hi) = q11EdgeS001G003082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1fb62fef7b111ce8 : q11EdgeS001G003082P08AtanPositive.lo = N3.frac (541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cea133b64b2b9a0 : q11EdgeS001G003082P08AtanPositive.hi = N3.frac (541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P08AtanPositive_exact : atanP q11EdgeS001G003082P08AtanMagnitude = q11EdgeS001G003082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082P08AtanMagnitude q11EdgeS001G003082P08AtanReduced q11EdgeS001G003082P08AtanShifted q11EdgeS001G003082P08AtanPositive
    q11EdgeS001G003082P08AtanReduced_exact q11EdgeS001G003082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P08AtanMagnitude = N3.frac (360887560356143667311) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (360887560356143667311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337002525443643667310 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082P08AtanShifted.lo = N3.frac (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56cefea30087f584
  have hBridge24 : q11EdgeS001G003082P08AtanShifted.hi = N3.frac (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af233acb7808c558
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1247312980725083157836280793645333371450080070454921826985086932520408821833307135007516147472555255090789558951230655559449111524988907251040985442596968309 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P08AtanShifted.hi) = N3.frac (541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1247312980707916375101876871602671360619914709400144463115821011960055898356413006704999802185841666185691383479115027578294295104048100365329563953196411019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P08AtanShifted.lo) = N3.frac (541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082P08AtanPositive.lo = N3.frac (541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fb62fef7b111ce8
  have hBridge46 : q11EdgeS001G003082P08AtanPositive.hi = N3.frac (541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4cea133b64b2b9a0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P08AtanShifted.hi) = q11EdgeS001G003082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P08AtanShifted.lo) = q11EdgeS001G003082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082P08AtanValue_exact : atanI q11EdgeS001G003082P08AtanArgument = q11EdgeS001G003082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082P08AtanArgument q11EdgeS001G003082P08AtanMagnitude q11EdgeS001G003082P08AtanPositive q11EdgeS001G003082P08AtanValue
    q11EdgeS001G003082P08AtanMagnitude_exact q11EdgeS001G003082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P08AtanArgument = N3.frac (360887560356143667311) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (360887560356143667311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360887560356143667311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P08AtanPositive.lo = N3.frac (541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fb62fef7b111ce8
  have hBridge10 : q11EdgeS001G003082P08AtanPositive.hi = N3.frac (541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4cea133b64b2b9a0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1654444562735 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16500924617272773802770419525649733191249942328858138377979674713981173399027864033372008081925849750317093884644754478273439934952940610989779208858705742201263275114496 rfl
  have hInt13 : (541672600397193010569174176216552289074317816379126437513566483414088080130064220053319920837083827110522399488945413690293203053731311318779980520058253482716764397757471 : Int) * 1099511627776 < ((1654444562735 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 343484133812125933557444741347395197989410802212181542877574181916610493737321172403925114254061339602372580643006474522239722470099323866762133694616494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G003082P08AtanPositive.lo) = N3.frac (1654444562735) 1099511627776 := root129_rdn_cert (1654444562735 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1654444562737 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16529395617119393482415685530336492243650467539577059279991589701055337563148286358638117695291622961619164621636180164276061551541289803093753335203647210190240871350271 rfl
  have hInt17 : (541672600397520440966756647018851374797668371878902912548445959022481162361203403831989014298626045713902926838603629284524356512523376188867068989275755659178094763056097 : Int) * 1099511627776 ≤ (1654444562737 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 343455662812279313877799475342708438937010277001462621975562266929536329573200750078659004640695566391070509906015048836237100853510974674658159568271552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G003082P08AtanPositive.hi) = N3.frac (1654444562737) 1099511627776 := root129_rup_cert (1654444562737 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082P08AtanValue.lo = N3.frac (1654444562735) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G003082P08AtanValue.hi = N3.frac (1654444562737) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654444562735 : Int) * 1099511627776 = (1654444562735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082P08AtanPositive.lo) = q11EdgeS001G003082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654444562737 : Int) * 1099511627776 = (1654444562737 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082P08AtanPositive.hi) = q11EdgeS001G003082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082P08 : EV := ⟨⟨((-479040921587 : Rat) / 549755813888), ((-958081841163 : Rat) / 1099511627776)⟩, ⟨((159466560465 : Rat) / 1099511627776), ((159466562207 : Rat) / 1099511627776)⟩, ⟨((1654444562735 : Rat) / 1099511627776), ((1654444562737 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G003082P08AtU_exact : edge q11EdgeS001G003082P08U q11EdgeS001G003082Y = q11EdgeS001G003082P08 := by
  refine q11Edge082_exact q11EdgeS001G003082P08U q11EdgeS001G003082Y q11EdgeS001G003082P08LogArgument q11EdgeS001G003082P08AtanArgument q11EdgeS001G003082P08LogValue q11EdgeS001G003082P08AtanValue q11EdgeS001G003082P08
    q11EdgeS001G003082P08LogArgument_exact q11EdgeS001G003082P08AtanArgument_exact q11EdgeS001G003082P08LogValue_exact q11EdgeS001G003082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P08U = N3.frac (360887560356143667311) (312848121442548445000) := rfl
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
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (360887560356143667311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360887560356143667311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082P08LogValue.lo = N3.frac (159466560465) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G003082P08LogValue.hi = N3.frac (159466562207) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159466560465 : Int) * (1099511627776 : Int) = (159466560465 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.lo) = N3.frac (159466560465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159466562207 : Int) * (1099511627776 : Int) = (159466562207 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.hi) = N3.frac (159466562207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082P08AtanValue.lo = N3.frac (1654444562735) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G003082P08AtanValue.hi = N3.frac (1654444562737) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159466560465 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940045067311 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.lo) - (1 : Rat)) = N3.frac (-940045067311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (360887560356143667311 : Int) * (-940045067311 : Int) * (343980147253960170027687608320000 : Int) = (-339250570966693648869755385370721 : Int) * 312848121442548445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.lo) - (1 : Rat))) = N3.frac (-339250570966693648869755385370721) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (1654444562735 : Int) * (2149875920337251062673047552 : Int) = (246977913385757946785546875 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082P08AtanValue.lo) = N3.frac (246977913385757946785546875) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-339250570966693648869755385370721 : Int) * 2149875920337251062673047552 + (246977913385757946785546875 : Int) * 343980147253960170027687608320000) * (343980147253960170027687608320000 : Int) = (-299734104824972377384067885370721 : Int) * 343980147253960170027687608320000 * 2149875920337251062673047552 := rfl
  have hBridge57 : ((q11EdgeS001G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P08AtanValue.lo)) = N3.frac (-299734104824972377384067885370721) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159466562207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940045065569 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940045065569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (360887560356143667311 : Int) * (-940045065569 : Int) * (343980147253960170027687608320000 : Int) = (-339250570338027518729353116914959 : Int) * 312848121442548445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.hi) - (1 : Rat))) = N3.frac (-339250570338027518729353116914959) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (1654444562737 : Int) * (2149875920337251062673047552 : Int) = (246977913386056509721953125 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082P08AtanValue.hi) = N3.frac (246977913386056509721953125) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-339250570338027518729353116914959 : Int) * 2149875920337251062673047552 + (246977913386056509721953125 : Int) * 343980147253960170027687608320000) * (343980147253960170027687608320000 : Int) = (-299734104196258477173840616914959 : Int) * 343980147253960170027687608320000 * 2149875920337251062673047552 := rfl
  have hBridge77 : ((q11EdgeS001G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P08AtanValue.hi)) = N3.frac (-299734104196258477173840616914959) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343980147253960170027687608320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-958081843174 : Int) * 343980147253960170027687608320000 ≤ (-299734104824972377384067885370721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250500139116325019857753686933504 rfl
  have hInt80 : (-299734104824972377384067885370721 : Int) * 1099511627776 < ((-958081843174 : Int)+1) * 343980147253960170027687608320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93480008137635150169933921386495 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P08AtanValue.lo))) = N3.frac (-958081843174) 1099511627776 := root129_rdn_cert (-958081843174 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343980147253960170027687608320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-958081841163 : Int)-1) * 343980147253960170027687608320000 < (-299734104196258477173840616914959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128647984200995806902675430178815 rfl
  have hInt84 : (-299734104196258477173840616914959 : Int) * 1099511627776 ≤ (-958081841163 : Int) * 343980147253960170027687608320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215332163052964363125012178141184 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P08AtanValue.hi))) = N3.frac (-958081841163) 1099511627776 := root129_rup_cert (-958081841163 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082P08.g.lo = N3.frac (-479040921587) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-958081843174 : Int) * 549755813888 = (-479040921587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P08AtanValue.lo))) = q11EdgeS001G003082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082P08.g.hi = N3.frac (-958081841163) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-958081841163 : Int) * 1099511627776 = (-958081841163 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P08AtanValue.hi))) = q11EdgeS001G003082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082P08.l.lo = N3.frac (159466560465) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159466560465 : Int) * 1099511627776 = (159466560465 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.lo) = q11EdgeS001G003082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082P08.l.hi = N3.frac (159466562207) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159466562207 : Int) * 1099511627776 = (159466562207 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P08LogValue.hi) = q11EdgeS001G003082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082P08.a.lo = N3.frac (1654444562735) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654444562735 : Int) * 1099511627776 = (1654444562735 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G003082P08AtanValue.lo = q11EdgeS001G003082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082P08.a.hi = N3.frac (1654444562737) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654444562737 : Int) * 1099511627776 = (1654444562737 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G003082P08AtanValue.hi = q11EdgeS001G003082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082P08_exact : edge (q11EdgeS001G003082X - pinnedEdge 8) q11EdgeS001G003082Y = q11EdgeS001G003082P08 := by
  rw [q11EdgeS001G003082P08U_exact]
  exact q11EdgeS001G003082P08AtU_exact

end Li2Lean.P0.Q11Data
end
