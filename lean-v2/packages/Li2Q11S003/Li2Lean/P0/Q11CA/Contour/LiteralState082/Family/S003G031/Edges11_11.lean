/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G031.Coordinates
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
def q11EdgeS003G031082F02U : Rat := ((6245520929689357890221 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082F02LogArgument : Rat := ((39320425954713037126048919171427948287428841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082F02AtanArgument : Rat := ((6245520929689357890221 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082F02U_exact : q11EdgeS003G031082X + frequencyEdge 2 = q11EdgeS003G031082F02U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 2 + (5 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (6245520929689357890221 : Int) * 1297885322022877645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G031082X + frequencyEdge 2) = N3.frac (6245520929689357890221) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082F02U = N3.frac (6245520929689357890221) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6245520929689357890221 : Int) * 1297885322022877645000 = (6245520929689357890221 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X + frequencyEdge 2) = q11EdgeS003G031082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082F02LogArgument_exact : q11EdgeS003G031082F02U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082F02LogArgument := by
  have hBridge1 : q11EdgeS003G031082F02U = N3.frac (6245520929689357890221) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6245520929689357890221 : Int) * (6245520929689357890221 : Int) * (1684506309122428803295376766640746025000000 : Int) = (39006531683187821303368294171427948287428841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082F02U * q11EdgeS003G031082F02U) = N3.frac (39006531683187821303368294171427948287428841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02U ^ 2) = (q11EdgeS003G031082F02U * q11EdgeS003G031082F02U) := pow_two q11EdgeS003G031082F02U
  have hBridge8 : (q11EdgeS003G031082F02U ^ 2) = N3.frac (39006531683187821303368294171427948287428841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt10 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112052536165000000 : Int) * (112052536165000000 : Int) * (67380252364897152131815070665629841 : Int) = (12555770861008632907225000000000000 : Int) * 259577064404575529 * 259577064404575529 := rfl
  have hBridge14 : (q11EdgeS003G031082Y * q11EdgeS003G031082Y) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G031082Y ^ 2) = (q11EdgeS003G031082Y * q11EdgeS003G031082Y) := pow_two q11EdgeS003G031082Y
  have hBridge16 : (q11EdgeS003G031082Y ^ 2) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := hBridge15.trans hBridge14
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39006531683187821303368294171427948287428841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (39320425954713037126048919171427948287428841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082F02U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (39320425954713037126048919171427948287428841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082F02LogArgument = N3.frac (39320425954713037126048919171427948287428841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39320425954713037126048919171427948287428841 : Int) * 1684506309122428803295376766640746025000000 = (39320425954713037126048919171427948287428841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082F02U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082F02AtanArgument_exact : q11EdgeS003G031082F02U / q11EdgeS003G031082Y = q11EdgeS003G031082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G031082F02U = N3.frac (6245520929689357890221) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6245520929689357890221 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (6245520929689357890221 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082F02U / q11EdgeS003G031082Y) = N3.frac (6245520929689357890221) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082F02AtanArgument = N3.frac (6245520929689357890221) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6245520929689357890221 : Int) * 560262680825000000000 = (6245520929689357890221 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082F02U / q11EdgeS003G031082Y) = q11EdgeS003G031082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082F02LogK : Int := 5
def q11EdgeS003G031082F02LogDown : Rat := ((802038876913 : Rat) / 1099511627776)
def q11EdgeS003G031082F02LogUp : Rat := ((401019438457 : Rat) / 549755813888)
def q11EdgeS003G031082F02LogY : Rat := ((-297472750863 : Rat) / 1901550504689)
theorem q11EdgeS003G031082F02LogK_exact : logRed q11EdgeS003G031082F02LogArgument = q11EdgeS003G031082F02LogK := by
  have hBridge1 : q11EdgeS003G031082F02LogArgument = N3.frac (39320425954713037126048919171427948287428841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-191991849956769618817153159660003708827239 : Int) * 39320425954713037126048919171427948287428841 + (4481551229135149686616415624240647283598431 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082F02LogArgument.num = (39320425954713037126048919171427948287428841 : Int) ∧ q11EdgeS003G031082F02LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (-191991849956769618817153159660003708827239) (4481551229135149686616415624240647283598431) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 39320425954713037126048919171427948287428841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (39320425954713037126048919171427948287428841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 39320425954713037126048919171427948287428841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1684506309122428803295376766640746025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1684506309122428803295376766640746025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1684506309122428803295376766640746025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26952100945958860852726028266251936400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39320425954713037126048919171427948287428841 : Int) * 1 * (26952100945958860852726028266251936400000000 : Int) = (39320425954713037126048919171427948287428841 : Int) * 1684506309122428803295376766640746025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082F02LogArgument / pow2z (4 : Int)) = N3.frac (39320425954713037126048919171427948287428841) (26952100945958860852726028266251936400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (26952100945958860852726028266251936400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26952100945958860852726028266251936399999999 rfl
  have hInt41 : (4 : Int) * 26952100945958860852726028266251936400000000 < (39320425954713037126048919171427948287428841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10152874080303667967242644449276099262286522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G031082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G031082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 39320425954713037126048919171427948287428841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G031082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G031082F02LogDown_exact : rdn (q11EdgeS003G031082F02LogArgument / pow2z q11EdgeS003G031082F02LogK) = q11EdgeS003G031082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G031082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F02LogArgument = N3.frac (39320425954713037126048919171427948287428841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53904201891917721705452056532503872800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39320425954713037126048919171427948287428841 : Int) * 1 * (53904201891917721705452056532503872800000000 : Int) = (39320425954713037126048919171427948287428841 : Int) * 1684506309122428803295376766640746025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F02LogArgument / pow2z q11EdgeS003G031082F02LogK) = N3.frac (39320425954713037126048919171427948287428841) (53904201891917721705452056532503872800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53904201891917721705452056532503872800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (802038876913 : Int) * 53904201891917721705452056532503872800000000 ≤ (39320425954713037126048919171427948287428841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26910980988317599286605391475827819279087616 rfl
  have hInt18 : (39320425954713037126048919171427948287428841 : Int) * 1099511627776 < ((802038876913 : Int)+1) * 53904201891917721705452056532503872800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26993220903600122418846665056676053520912383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082F02LogArgument / pow2z q11EdgeS003G031082F02LogK)) = N3.frac (802038876913) 1099511627776 := root129_rdn_cert (802038876913 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082F02LogDown = N3.frac (802038876913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (802038876913 : Int) * 1099511627776 = (802038876913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082F02LogArgument / pow2z q11EdgeS003G031082F02LogK)) = q11EdgeS003G031082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082F02LogUp_exact : rup (q11EdgeS003G031082F02LogArgument / pow2z q11EdgeS003G031082F02LogK) = q11EdgeS003G031082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G031082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F02LogArgument = N3.frac (39320425954713037126048919171427948287428841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53904201891917721705452056532503872800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39320425954713037126048919171427948287428841 : Int) * 1 * (53904201891917721705452056532503872800000000 : Int) = (39320425954713037126048919171427948287428841 : Int) * 1684506309122428803295376766640746025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F02LogArgument / pow2z q11EdgeS003G031082F02LogK) = N3.frac (39320425954713037126048919171427948287428841) (53904201891917721705452056532503872800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53904201891917721705452056532503872800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((802038876914 : Int)-1) * 53904201891917721705452056532503872800000000 < (39320425954713037126048919171427948287428841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26910980988317599286605391475827819279087615 rfl
  have hInt18 : (39320425954713037126048919171427948287428841 : Int) * 1099511627776 ≤ (802038876914 : Int) * 53904201891917721705452056532503872800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26993220903600122418846665056676053520912384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082F02LogArgument / pow2z q11EdgeS003G031082F02LogK)) = N3.frac (802038876914) 1099511627776 := root129_rup_cert (802038876914 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082F02LogUp = N3.frac (401019438457) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (802038876914 : Int) * 549755813888 = (401019438457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082F02LogArgument / pow2z q11EdgeS003G031082F02LogK)) = q11EdgeS003G031082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082F02LogY_exact : logCoordinate q11EdgeS003G031082F02LogDown = q11EdgeS003G031082F02LogY := by
  have hBridge1 : q11EdgeS003G031082F02LogDown = N3.frac (802038876913) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((802038876913 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-297472750863 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082F02LogDown - (1 : Rat)) = N3.frac (-297472750863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((802038876913 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1901550504689 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082F02LogDown + (1 : Rat)) = N3.frac (1901550504689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-297472750863 : Int) * 1099511627776 * (1901550504689 : Int) = (-297472750863 : Int) * 1099511627776 * (1901550504689 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082F02LogDown - (1 : Rat)) / (q11EdgeS003G031082F02LogDown + (1 : Rat))) = N3.frac (-297472750863) (1901550504689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082F02LogDown = ((q11EdgeS003G031082F02LogDown - (1 : Rat)) / (q11EdgeS003G031082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082F02LogDown = N3.frac (-297472750863) (1901550504689) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt23 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-297472750863 : Int) * 1901550504689 = (-297472750863 : Int) * 1901550504689 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082F02LogDown = q11EdgeS003G031082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082F02LogH0 : Rat := ((239949737631677674431481137364012488010324087204898670633539554229159489613761453385826154195846209311875578741774189252750732 : Rat) / 237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385)
def q11EdgeS003G031082F02LogH1 : Rat := ((66798425617908838015429565592315765972663611807291966360818605231563877101667725454775917642194899489 : Rat) / 197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555)
def q11EdgeS003G031082F02LogH2 : Rat := ((3705175550192930047066124966461350881543660362982022705221394194865539096672 : Rat) / 18201530904649575413065542131108656268897106849599819103824040416821356093985)
def q11EdgeS003G031082F02LogH3 : Rat := ((146613949075603462045644621492525627039134427789175 : Rat) / 1006751264520975243524568295497946033939199351551757)
def q11EdgeS003G031082F02LogH4 : Rat := ((40571247878266900926056852 : Rat) / 357973537866416070487685379)
def q11EdgeS003G031082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082F02LogP1 : Rat := ((88490037506000467244769 : Rat) / 3615894321882990610986721)
def q11EdgeS003G031082F02LogP2 : Rat := ((7830486737813369393050266584830545674157863361 : Rat) / 13074691747025652513306081759713584856353238331841)
def q11EdgeS003G031082F02LogP3 : Rat := ((692920065119344304773217513006300684802691201346930883506135644008609 : Rat) / 47276703648440455618352057483399107191940537271687841828114390693042483361)
def q11EdgeS003G031082F02LogP4 : Rat := ((61316522551071063658785274703210705640117880000385126774708611598654797387148221468746216321 : Rat) / 170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281)
def q11EdgeS003G031082F02LogP5 : Rat := ((5425901380281801873461637803377470194135256242725002306614503402254620524375845644332062988915188260592564529674849 : Rat) / 618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601)
def q11EdgeS003G031082F02LogP6 : Rat := ((480138216644996351855918441824731060304611726929136756869211805800709253724630204481657084858326737023817486142352050079503379518466114881 : Rat) / 2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321)
theorem q11EdgeS003G031082F02LogH6_exact : hsum (q11EdgeS003G031082F02LogY ^ 2) 6 0 = q11EdgeS003G031082F02LogH6 := by
  have hBridge1 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt2 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge6 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge8 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082F02LogH5_exact : hsum (q11EdgeS003G031082F02LogY ^ 2) 5 1 = q11EdgeS003G031082F02LogH5 := by
  have hBridge1 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt2 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge6 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge8 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88490037506000467244769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3615894321882990610986721 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH6)) = q11EdgeS003G031082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 5 0 q11EdgeS003G031082F02LogH6 q11EdgeS003G031082F02LogH5 q11EdgeS003G031082F02LogH6_exact hBridge32
theorem q11EdgeS003G031082F02LogH4_exact : hsum (q11EdgeS003G031082F02LogY ^ 2) 4 2 = q11EdgeS003G031082F02LogH4 := by
  have hBridge1 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt2 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge6 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge8 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F02LogH4 = N3.frac (40571247878266900926056852) (357973537866416070487685379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39774837540712896720853931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88490037506000467244769 : Int) * (1 : Int) * (39774837540712896720853931 : Int) = (88490037506000467244769 : Int) * 3615894321882990610986721 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH5) = N3.frac (88490037506000467244769) (39774837540712896720853931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39774837540712896720853931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (357973537866416070487685379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39774837540712896720853931 + (88490037506000467244769 : Int) * 9) * (357973537866416070487685379 : Int) = (40571247878266900926056852 : Int) * 9 * 39774837540712896720853931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH5)) = N3.frac (40571247878266900926056852) (357973537866416070487685379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (357973537866416070487685379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357973537866416070487685379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40571247878266900926056852 : Int) * 357973537866416070487685379 = (40571247878266900926056852 : Int) * 357973537866416070487685379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH5)) = q11EdgeS003G031082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 4 1 q11EdgeS003G031082F02LogH5 q11EdgeS003G031082F02LogH4 q11EdgeS003G031082F02LogH5_exact hBridge32
theorem q11EdgeS003G031082F02LogH3_exact : hsum (q11EdgeS003G031082F02LogY ^ 2) 3 3 = q11EdgeS003G031082F02LogH3 := by
  have hBridge1 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt2 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge6 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge8 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F02LogH3 = N3.frac (146613949075603462045644621492525627039134427789175) (1006751264520975243524568295497946033939199351551757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F02LogH4 = N3.frac (40571247878266900926056852) (357973537866416070487685379) := rfl
  have hInt19 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357973537866416070487685379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143821609217282177646366899356849433419885621650251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88490037506000467244769 : Int) * (40571247878266900926056852 : Int) * (143821609217282177646366899356849433419885621650251 : Int) = (398905694045897771325388876525170517035543734132 : Int) * 3615894321882990610986721 * 357973537866416070487685379 := rfl
  have hBridge23 : ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH4) = N3.frac (398905694045897771325388876525170517035543734132) (143821609217282177646366899356849433419885621650251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143821609217282177646366899356849433419885621650251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1006751264520975243524568295497946033939199351551757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143821609217282177646366899356849433419885621650251 + (398905694045897771325388876525170517035543734132 : Int) * 7) * (1006751264520975243524568295497946033939199351551757 : Int) = (146613949075603462045644621492525627039134427789175 : Int) * 7 * 143821609217282177646366899356849433419885621650251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH4)) = N3.frac (146613949075603462045644621492525627039134427789175) (1006751264520975243524568295497946033939199351551757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1006751264520975243524568295497946033939199351551757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1006751264520975243524568295497946033939199351551757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146613949075603462045644621492525627039134427789175 : Int) * 1006751264520975243524568295497946033939199351551757 = (146613949075603462045644621492525627039134427789175 : Int) * 1006751264520975243524568295497946033939199351551757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH4)) = q11EdgeS003G031082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 3 2 q11EdgeS003G031082F02LogH4 q11EdgeS003G031082F02LogH3 q11EdgeS003G031082F02LogH4_exact hBridge32
theorem q11EdgeS003G031082F02LogH2_exact : hsum (q11EdgeS003G031082F02LogY ^ 2) 2 4 = q11EdgeS003G031082F02LogH2 := by
  have hBridge1 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt2 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge6 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge8 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F02LogH2 = N3.frac (3705175550192930047066124966461350881543660362982022705221394194865539096672) (18201530904649575413065542131108656268897106849599819103824040416821356093985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F02LogH3 = N3.frac (146613949075603462045644621492525627039134427789175) (1006751264520975243524568295497946033939199351551757) := rfl
  have hInt19 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1006751264520975243524568295497946033939199351551757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3640306180929915082613108426221731253779421369919963820764808083364271218797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88490037506000467244769 : Int) * (146613949075603462045644621492525627039134427789175 : Int) * (3640306180929915082613108426221731253779421369919963820764808083364271218797 : Int) = (12973873852602992890603308047923925552847798612411776891317222300253575575 : Int) * 3615894321882990610986721 * 1006751264520975243524568295497946033939199351551757 := rfl
  have hBridge23 : ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH3) = N3.frac (12973873852602992890603308047923925552847798612411776891317222300253575575) (3640306180929915082613108426221731253779421369919963820764808083364271218797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3640306180929915082613108426221731253779421369919963820764808083364271218797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18201530904649575413065542131108656268897106849599819103824040416821356093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3640306180929915082613108426221731253779421369919963820764808083364271218797 + (12973873852602992890603308047923925552847798612411776891317222300253575575 : Int) * 5) * (18201530904649575413065542131108656268897106849599819103824040416821356093985 : Int) = (3705175550192930047066124966461350881543660362982022705221394194865539096672 : Int) * 5 * 3640306180929915082613108426221731253779421369919963820764808083364271218797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH3)) = N3.frac (3705175550192930047066124966461350881543660362982022705221394194865539096672) (18201530904649575413065542131108656268897106849599819103824040416821356093985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18201530904649575413065542131108656268897106849599819103824040416821356093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18201530904649575413065542131108656268897106849599819103824040416821356093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3705175550192930047066124966461350881543660362982022705221394194865539096672 : Int) * 18201530904649575413065542131108656268897106849599819103824040416821356093985 = (3705175550192930047066124966461350881543660362982022705221394194865539096672 : Int) * 18201530904649575413065542131108656268897106849599819103824040416821356093985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH3)) = q11EdgeS003G031082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 2 3 q11EdgeS003G031082F02LogH3 q11EdgeS003G031082F02LogH2 q11EdgeS003G031082F02LogH3_exact hBridge32
theorem q11EdgeS003G031082F02LogH1_exact : hsum (q11EdgeS003G031082F02LogY ^ 2) 1 5 = q11EdgeS003G031082F02LogH1 := by
  have hBridge1 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt2 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge6 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge8 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F02LogH1 = N3.frac (66798425617908838015429565592315765972663611807291966360818605231563877101667725454775917642194899489) (197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F02LogH2 = N3.frac (3705175550192930047066124966461350881543660362982022705221394194865539096672) (18201530904649575413065542131108656268897106849599819103824040416821356093985) := rfl
  have hInt19 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18201530904649575413065542131108656268897106849599819103824040416821356093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65814812247700173125555136198652506354129874763101631846810401820578040258017208221766417787262973185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88490037506000467244769 : Int) * (3705175550192930047066124966461350881543660362982022705221394194865539096672 : Int) * (65814812247700173125555136198652506354129874763101631846810401820578040258017208221766417787262973185 : Int) = (327871123402888296624809797887753206177912348063444838002734470328612281216839077669833284977308768 : Int) * 3615894321882990610986721 * 18201530904649575413065542131108656268897106849599819103824040416821356093985 := rfl
  have hBridge23 : ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH2) = N3.frac (327871123402888296624809797887753206177912348063444838002734470328612281216839077669833284977308768) (65814812247700173125555136198652506354129874763101631846810401820578040258017208221766417787262973185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65814812247700173125555136198652506354129874763101631846810401820578040258017208221766417787262973185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65814812247700173125555136198652506354129874763101631846810401820578040258017208221766417787262973185 + (327871123402888296624809797887753206177912348063444838002734470328612281216839077669833284977308768 : Int) * 3) * (197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555 : Int) = (66798425617908838015429565592315765972663611807291966360818605231563877101667725454775917642194899489 : Int) * 3 * 65814812247700173125555136198652506354129874763101631846810401820578040258017208221766417787262973185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH2)) = N3.frac (66798425617908838015429565592315765972663611807291966360818605231563877101667725454775917642194899489) (197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66798425617908838015429565592315765972663611807291966360818605231563877101667725454775917642194899489 : Int) * 197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555 = (66798425617908838015429565592315765972663611807291966360818605231563877101667725454775917642194899489 : Int) * 197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH2)) = q11EdgeS003G031082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 1 4 q11EdgeS003G031082F02LogH2 q11EdgeS003G031082F02LogH1 q11EdgeS003G031082F02LogH2_exact hBridge32
theorem q11EdgeS003G031082F02LogH0_exact : hsum (q11EdgeS003G031082F02LogY ^ 2) 0 6 = q11EdgeS003G031082F02LogH0 := by
  have hBridge1 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt2 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge6 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge8 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F02LogH0 = N3.frac (239949737631677674431481137364012488010324087204898670633539554229159489613761453385826154195846209311875578741774189252750732) (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F02LogH1 = N3.frac (66798425617908838015429565592315765972663611807291966360818605231563877101667725454775917642194899489) (197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555) := rfl
  have hInt19 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88490037506000467244769 : Int) * (66798425617908838015429565592315765972663611807291966360818605231563877101667725454775917642194899489 : Int) * (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 : Int) = (1970331729423511837496396089820863604707310843825645834276980769870344372073734641632698990703096205379031908271488238674347 : Int) * 3615894321882990610986721 * 197444436743100519376665408595957519062389624289304895540431205461734120774051624665299253361788919555 := rfl
  have hBridge23 : ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH1) = N3.frac (1970331729423511837496396089820863604707310843825645834276980769870344372073734641632698990703096205379031908271488238674347) (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 + (1970331729423511837496396089820863604707310843825645834276980769870344372073734641632698990703096205379031908271488238674347 : Int) * 1) * (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 : Int) = (239949737631677674431481137364012488010324087204898670633539554229159489613761453385826154195846209311875578741774189252750732 : Int) * 1 * 237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH1)) = N3.frac (239949737631677674431481137364012488010324087204898670633539554229159489613761453385826154195846209311875578741774189252750732) (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239949737631677674431481137364012488010324087204898670633539554229159489613761453385826154195846209311875578741774189252750732 : Int) * 237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 = (239949737631677674431481137364012488010324087204898670633539554229159489613761453385826154195846209311875578741774189252750732 : Int) * 237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082F02LogY ^ 2) * q11EdgeS003G031082F02LogH1)) = q11EdgeS003G031082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 0 5 q11EdgeS003G031082F02LogH1 q11EdgeS003G031082F02LogH0 q11EdgeS003G031082F02LogH1_exact hBridge32
theorem q11EdgeS003G031082F02LogP0_exact : (q11EdgeS003G031082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082F02LogP0 := by
  have hBridge1 : q11EdgeS003G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082F02LogP1_exact : (q11EdgeS003G031082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082F02LogP1 := by
  have hBridge1 : q11EdgeS003G031082F02LogP1 = N3.frac (88490037506000467244769) (3615894321882990610986721) := rfl
  have hBridge2 : q11EdgeS003G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt4 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge8 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge10 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (88490037506000467244769 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1 * 3615894321882990610986721 := rfl
  have hBridge15 : (q11EdgeS003G031082F02LogP0 * (q11EdgeS003G031082F02LogY ^ 2)) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88490037506000467244769 : Int) * 3615894321882990610986721 = (88490037506000467244769 : Int) * 3615894321882990610986721 := rfl
  have hBridge19 : (q11EdgeS003G031082F02LogP0 * (q11EdgeS003G031082F02LogY ^ 2)) = q11EdgeS003G031082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 0 q11EdgeS003G031082F02LogP0 q11EdgeS003G031082F02LogP1 q11EdgeS003G031082F02LogP0_exact hBridge19
theorem q11EdgeS003G031082F02LogP2_exact : (q11EdgeS003G031082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082F02LogP2 := by
  have hBridge1 : q11EdgeS003G031082F02LogP2 = N3.frac (7830486737813369393050266584830545674157863361) (13074691747025652513306081759713584856353238331841) := rfl
  have hBridge2 : q11EdgeS003G031082F02LogP1 = N3.frac (88490037506000467244769) (3615894321882990610986721) := rfl
  have hBridge3 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt4 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge8 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge10 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge9.trans hBridge8
  have hInt11 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13074691747025652513306081759713584856353238331841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88490037506000467244769 : Int) * (88490037506000467244769 : Int) * (13074691747025652513306081759713584856353238331841 : Int) = (7830486737813369393050266584830545674157863361 : Int) * 3615894321882990610986721 * 3615894321882990610986721 := rfl
  have hBridge15 : (q11EdgeS003G031082F02LogP1 * (q11EdgeS003G031082F02LogY ^ 2)) = N3.frac (7830486737813369393050266584830545674157863361) (13074691747025652513306081759713584856353238331841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13074691747025652513306081759713584856353238331841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13074691747025652513306081759713584856353238331841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7830486737813369393050266584830545674157863361 : Int) * 13074691747025652513306081759713584856353238331841 = (7830486737813369393050266584830545674157863361 : Int) * 13074691747025652513306081759713584856353238331841 := rfl
  have hBridge19 : (q11EdgeS003G031082F02LogP1 * (q11EdgeS003G031082F02LogY ^ 2)) = q11EdgeS003G031082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 1 q11EdgeS003G031082F02LogP1 q11EdgeS003G031082F02LogP2 q11EdgeS003G031082F02LogP1_exact hBridge19
theorem q11EdgeS003G031082F02LogP3_exact : (q11EdgeS003G031082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082F02LogP3 := by
  have hBridge1 : q11EdgeS003G031082F02LogP3 = N3.frac (692920065119344304773217513006300684802691201346930883506135644008609) (47276703648440455618352057483399107191940537271687841828114390693042483361) := rfl
  have hBridge2 : q11EdgeS003G031082F02LogP2 = N3.frac (7830486737813369393050266584830545674157863361) (13074691747025652513306081759713584856353238331841) := rfl
  have hBridge3 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt4 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge8 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge10 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge9.trans hBridge8
  have hInt11 : (13074691747025652513306081759713584856353238331841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47276703648440455618352057483399107191940537271687841828114390693042483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7830486737813369393050266584830545674157863361 : Int) * (88490037506000467244769 : Int) * (47276703648440455618352057483399107191940537271687841828114390693042483361 : Int) = (692920065119344304773217513006300684802691201346930883506135644008609 : Int) * 13074691747025652513306081759713584856353238331841 * 3615894321882990610986721 := rfl
  have hBridge15 : (q11EdgeS003G031082F02LogP2 * (q11EdgeS003G031082F02LogY ^ 2)) = N3.frac (692920065119344304773217513006300684802691201346930883506135644008609) (47276703648440455618352057483399107191940537271687841828114390693042483361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47276703648440455618352057483399107191940537271687841828114390693042483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47276703648440455618352057483399107191940537271687841828114390693042483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (692920065119344304773217513006300684802691201346930883506135644008609 : Int) * 47276703648440455618352057483399107191940537271687841828114390693042483361 = (692920065119344304773217513006300684802691201346930883506135644008609 : Int) * 47276703648440455618352057483399107191940537271687841828114390693042483361 := rfl
  have hBridge19 : (q11EdgeS003G031082F02LogP2 * (q11EdgeS003G031082F02LogY ^ 2)) = q11EdgeS003G031082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 2 q11EdgeS003G031082F02LogP2 q11EdgeS003G031082F02LogP3 q11EdgeS003G031082F02LogP2_exact hBridge19
theorem q11EdgeS003G031082F02LogP4_exact : (q11EdgeS003G031082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082F02LogP4 := by
  have hBridge1 : q11EdgeS003G031082F02LogP4 = N3.frac (61316522551071063658785274703210705640117880000385126774708611598654797387148221468746216321) (170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281) := rfl
  have hBridge2 : q11EdgeS003G031082F02LogP3 = N3.frac (692920065119344304773217513006300684802691201346930883506135644008609) (47276703648440455618352057483399107191940537271687841828114390693042483361) := rfl
  have hBridge3 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt4 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge8 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge10 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge9.trans hBridge8
  have hInt11 : (47276703648440455618352057483399107191940537271687841828114390693042483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (692920065119344304773217513006300684802691201346930883506135644008609 : Int) * (88490037506000467244769 : Int) * (170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281 : Int) = (61316522551071063658785274703210705640117880000385126774708611598654797387148221468746216321 : Int) * 47276703648440455618352057483399107191940537271687841828114390693042483361 * 3615894321882990610986721 := rfl
  have hBridge15 : (q11EdgeS003G031082F02LogP3 * (q11EdgeS003G031082F02LogY ^ 2)) = N3.frac (61316522551071063658785274703210705640117880000385126774708611598654797387148221468746216321) (170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61316522551071063658785274703210705640117880000385126774708611598654797387148221468746216321 : Int) * 170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281 = (61316522551071063658785274703210705640117880000385126774708611598654797387148221468746216321 : Int) * 170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281 := rfl
  have hBridge19 : (q11EdgeS003G031082F02LogP3 * (q11EdgeS003G031082F02LogY ^ 2)) = q11EdgeS003G031082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 3 q11EdgeS003G031082F02LogP3 q11EdgeS003G031082F02LogP4 q11EdgeS003G031082F02LogP3_exact hBridge19
theorem q11EdgeS003G031082F02LogP5_exact : (q11EdgeS003G031082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082F02LogP5 := by
  have hBridge1 : q11EdgeS003G031082F02LogP5 = N3.frac (5425901380281801873461637803377470194135256242725002306614503402254620524375845644332062988915188260592564529674849) (618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601) := rfl
  have hBridge2 : q11EdgeS003G031082F02LogP4 = N3.frac (61316522551071063658785274703210705640117880000385126774708611598654797387148221468746216321) (170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281) := rfl
  have hBridge3 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt4 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge8 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge10 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge9.trans hBridge8
  have hInt11 : (170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61316522551071063658785274703210705640117880000385126774708611598654797387148221468746216321 : Int) * (88490037506000467244769 : Int) * (618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601 : Int) = (5425901380281801873461637803377470194135256242725002306614503402254620524375845644332062988915188260592564529674849 : Int) * 170947564279740709417026327788707808712025648735328913887819225507994909761083657718873812434449281 * 3615894321882990610986721 := rfl
  have hBridge15 : (q11EdgeS003G031082F02LogP4 * (q11EdgeS003G031082F02LogY ^ 2)) = N3.frac (5425901380281801873461637803377470194135256242725002306614503402254620524375845644332062988915188260592564529674849) (618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5425901380281801873461637803377470194135256242725002306614503402254620524375845644332062988915188260592564529674849 : Int) * 618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601 = (5425901380281801873461637803377470194135256242725002306614503402254620524375845644332062988915188260592564529674849 : Int) * 618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601 := rfl
  have hBridge19 : (q11EdgeS003G031082F02LogP4 * (q11EdgeS003G031082F02LogY ^ 2)) = q11EdgeS003G031082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 4 q11EdgeS003G031082F02LogP4 q11EdgeS003G031082F02LogP5 q11EdgeS003G031082F02LogP4_exact hBridge19
theorem q11EdgeS003G031082F02LogP6_exact : (q11EdgeS003G031082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082F02LogP6 := by
  have hBridge1 : q11EdgeS003G031082F02LogP6 = N3.frac (480138216644996351855918441824731060304611726929136756869211805800709253724630204481657084858326737023817486142352050079503379518466114881) (2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321) := rfl
  have hBridge2 : q11EdgeS003G031082F02LogP5 = N3.frac (5425901380281801873461637803377470194135256242725002306614503402254620524375845644332062988915188260592564529674849) (618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601) := rfl
  have hBridge3 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hInt4 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge8 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge10 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge9.trans hBridge8
  have hInt11 : (618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5425901380281801873461637803377470194135256242725002306614503402254620524375845644332062988915188260592564529674849 : Int) * (88490037506000467244769 : Int) * (2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321 : Int) = (480138216644996351855918441824731060304611726929136756869211805800709253724630204481657084858326737023817486142352050079503379518466114881 : Int) * 618128327018841980763596730582315907547056561976813051426656034959192585043344724010892091441930163912978043723383638997601 * 3615894321882990610986721 := rfl
  have hBridge15 : (q11EdgeS003G031082F02LogP5 * (q11EdgeS003G031082F02LogY ^ 2)) = N3.frac (480138216644996351855918441824731060304611726929136756869211805800709253724630204481657084858326737023817486142352050079503379518466114881) (2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (480138216644996351855918441824731060304611726929136756869211805800709253724630204481657084858326737023817486142352050079503379518466114881 : Int) * 2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321 = (480138216644996351855918441824731060304611726929136756869211805800709253724630204481657084858326737023817486142352050079503379518466114881 : Int) * 2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321 := rfl
  have hBridge19 : (q11EdgeS003G031082F02LogP5 * (q11EdgeS003G031082F02LogY ^ 2)) = q11EdgeS003G031082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02LogY ^ 2) 5 q11EdgeS003G031082F02LogP5 q11EdgeS003G031082F02LogP6 q11EdgeS003G031082F02LogP5_exact hBridge19
def q11EdgeS003G031082F02LogPositive : QI := ⟨((865940063419 : Rat) / 274877906944), ((1731880126915 : Rat) / 549755813888)⟩
theorem q11EdgeS003G031082F02LogPositive_exact : logPos q11EdgeS003G031082F02LogArgument q11EdgeS003G031082F02LogK = q11EdgeS003G031082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082F02LogArgument q11EdgeS003G031082F02LogK q11EdgeS003G031082F02LogDown q11EdgeS003G031082F02LogUp q11EdgeS003G031082F02LogY q11EdgeS003G031082F02LogH0 q11EdgeS003G031082F02LogP6 q11EdgeS003G031082F02LogPositive
    q11EdgeS003G031082F02LogDown_exact q11EdgeS003G031082F02LogUp_exact q11EdgeS003G031082F02LogY_exact q11EdgeS003G031082F02LogH0_exact q11EdgeS003G031082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F02LogDown = N3.frac (802038876913) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082F02LogUp = N3.frac (401019438457) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G031082F02LogY = N3.frac (-297472750863) (1901550504689) := rfl
  have hBridge7 : q11EdgeS003G031082F02LogH0 = N3.frac (239949737631677674431481137364012488010324087204898670633539554229159489613761453385826154195846209311875578741774189252750732) (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385) := rfl
  have hBridge8 : q11EdgeS003G031082F02LogP6 = N3.frac (480138216644996351855918441824731060304611726929136756869211805800709253724630204481657084858326737023817486142352050079503379518466114881) (2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (802038876913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802038876912 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1901550504689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1901550504688 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-297472750863 : Int) * 1 < (0 : Int) * 1901550504689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297472750862 rfl
  have hBridge16 : q11EdgeS003G031082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G031082F02LogY) = N3.frac (297472750863) (1901550504689) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-297472750863) (1901550504689))
  have hInt18 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-297472750863 : Int) * (239949737631677674431481137364012488010324087204898670633539554229159489613761453385826154195846209311875578741774189252750732 : Int) * (452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 : Int) = (-71378508522150268502875213539168767387915911764990708282530806187066838863766696919354651382530381532094514702305732410187330637676881716 : Int) * 1901550504689 * 237979405902254162593984741274191624405616776361073024799262573459289145241687718744193455205143113106496546833502701014076385 := rfl
  have hBridge22 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0) = N3.frac (-71378508522150268502875213539168767387915911764990708282530806187066838863766696919354651382530381532094514702305732410187330637676881716) (452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-71378508522150268502875213539168767387915911764990708282530806187066838863766696919354651382530381532094514702305732410187330637676881716 : Int) * (452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 : Int) = (-142757017044300537005750427078337534775831823529981416565061612374133677727533393838709302765060763064189029404611464820374661275353763432 : Int) * 1 * 452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) = N3.frac (-142757017044300537005750427078337534775831823529981416565061612374133677727533393838709302765060763064189029404611464820374661275353763432) (452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4250130257359542188209965768504956413279252332891242828766127628895781726414376754587042070376823319378940956113297804110026887666008471137084431268344854789169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297472750863 : Int) * (480138216644996351855918441824731060304611726929136756869211805800709253724630204481657084858326737023817486142352050079503379518466114881 : Int) * (4250130257359542188209965768504956413279252332891242828766127628895781726414376754587042070376823319378940956113297804110026887666008471137084431268344854789169 : Int) = (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303 : Int) * 1901550504689 * 2235086707862463087382047624699178434159284570732335258307474664854829268489099981642166356589901384858773596867665838166034387467213323181961856321 := rfl
  have hBridge32 : ((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) = N3.frac (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303) (4250130257359542188209965768504956413279252332891242828766127628895781726414376754587042070376823319378940956113297804110026887666008471137084431268344854789169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1901550504689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-297472750863 : Int) * (-297472750863 : Int) * (3615894321882990610986721 : Int) = (88490037506000467244769 : Int) * 1901550504689 * 1901550504689 := rfl
  have hBridge37 : (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) = N3.frac (88490037506000467244769) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G031082F02LogY ^ 2) = (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogY) := pow_two q11EdgeS003G031082F02LogY
  have hBridge39 : (q11EdgeS003G031082F02LogY ^ 2) = N3.frac (88490037506000467244769) (3615894321882990610986721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3615894321882990610986721 - (88490037506000467244769 : Int) * 1) * (3615894321882990610986721 : Int) = (3527404284376990143741952 : Int) * 1 * 3615894321882990610986721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2)) = N3.frac (3527404284376990143741952) (3615894321882990610986721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4250130257359542188209965768504956413279252332891242828766127628895781726414376754587042070376823319378940956113297804110026887666008471137084431268344854789169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3615894321882990610986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4146118869747063281386488366388908478746012312296369877002888200098351661415309845770161021700032223449708094978182176419257159125068691065332935135768742985728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3527404284376990143741952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303 : Int) * 3615894321882990610986721 * (4146118869747063281386488366388908478746012312296369877002888200098351661415309845770161021700032223449708094978182176419257159125068691065332935135768742985728 : Int) = (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303 : Int) * 4250130257359542188209965768504956413279252332891242828766127628895781726414376754587042070376823319378940956113297804110026887666008471137084431268344854789169 * (3527404284376990143741952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))) = N3.frac (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303) (4146118869747063281386488366388908478746012312296369877002888200098351661415309845770161021700032223449708094978182176419257159125068691065332935135768742985728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4146118869747063281386488366388908478746012312296369877002888200098351661415309845770161021700032223449708094978182176419257159125068691065332935135768742985728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2073059434873531640693244183194454239373006156148184938501444100049175830707654922885080510850016111724854047489091088209628579562534345532666467567884371492864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303 : Int) * (2073059434873531640693244183194454239373006156148184938501444100049175830707654922885080510850016111724854047489091088209628579562534345532666467567884371492864 : Int) = (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303 : Int) * 1 * 4146118869747063281386488366388908478746012312296369877002888200098351661415309845770161021700032223449708094978182176419257159125068691065332935135768742985728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2)))) = N3.frac (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303) (2073059434873531640693244183194454239373006156148184938501444100049175830707654922885080510850016111724854047489091088209628579562534345532666467567884371492864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G031082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G031082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G031082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G031082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((401019438457 : Int) * 1099511627776 - (802038876913 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G031082F02LogUp - q11EdgeS003G031082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (802038876913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (802038876913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (802038876913 : Int) = (1 : Int) * 1099511627776 * (802038876913 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G031082F02LogUp - q11EdgeS003G031082F02LogDown) / q11EdgeS003G031082F02LogDown) = N3.frac (1) (802038876913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2073059434873531640693244183194454239373006156148184938501444100049175830707654922885080510850016111724854047489091088209628579562534345532666467567884371492864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-142757017044300537005750427078337534775831823529981416565061612374133677727533393838709302765060763064189029404611464820374661275353763432 : Int) * 2073059434873531640693244183194454239373006156148184938501444100049175830707654922885080510850016111724854047489091088209628579562534345532666467567884371492864 - (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303 : Int) * 452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265) * (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 : Int) = (-251780856828461154095083086104996583574701639144490790322126289495941408062517346129618526236440827143711026643103321210767501040570185720800405398657314339486287 : Int) * 452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 * 2073059434873531640693244183194454239373006156148184938501444100049175830707654922885080510850016111724854047489091088209628579562534345532666467567884371492864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))))) = N3.frac (-251780856828461154095083086104996583574701639144490790322126289495941408062517346129618526236440827143711026643103321210767501040570185720800405398657314339486287) (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G031082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-251780856828461154095083086104996583574701639144490790322126289495941408062517346129618526236440827143711026643103321210767501040570185720800405398657314339486287 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640) * (15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 : Int) = (47956840521276840869391165034771096316563321690984325292422498419363082130553421348593696420269104862747339052410578394898128464398323508661987177570139191726806450357491309613 : Int) * 798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))))) + ((q11EdgeS003G031082F02LogK : Rat) * L2.lo)) = N3.frac (47956840521276840869391165034771096316563321690984325292422498419363082130553421348593696420269104862747339052410578394898128464398323508661987177570139191726806450357491309613) (15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2073059434873531640693244183194454239373006156148184938501444100049175830707654922885080510850016111724854047489091088209628579562534345532666467567884371492864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-142757017044300537005750427078337534775831823529981416565061612374133677727533393838709302765060763064189029404611464820374661275353763432 : Int) * 2073059434873531640693244183194454239373006156148184938501444100049175830707654922885080510850016111724854047489091088209628579562534345532666467567884371492864 + (142828036099842119491179514316975381813971593134739286531810847382132722061925575624576724057459879093737777152406846346137408158263207499903249892303 : Int) * 452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265) * (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 : Int) = (-251780856718483566298204654096788357550630595147732663608377038866447055578275150141935833005516749619466919740925232803414229354044381438937735623731811922412977 : Int) * 452529859399019788283342750165504172318997310735723655200621559476540210729510704460154150033590600756131119235882785966961621989946669265 * 2073059434873531640693244183194454239373006156148184938501444100049175830707654922885080510850016111724854047489091088209628579562534345532666467567884371492864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))))) = N3.frac (-251780856718483566298204654096788357550630595147732663608377038866447055578275150141935833005516749619466919740925232803414229354044381438937735623731811922412977) (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (802038876913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-251780856718483566298204654096788357550630595147732663608377038866447055578275150141935833005516749619466919740925232803414229354044381438937735623731811922412977 : Int) * 802038876913 + (1 : Int) * 798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640) * (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 : Int) = (-251780856717488442613554532775759851390748591175912302940666634873881167620861129490767988255314748513796289887894537876767960899430637872635560706469832603403697 : Int) * 798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 * 802038876913 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))))) + ((q11EdgeS003G031082F02LogUp - q11EdgeS003G031082F02LogDown) / q11EdgeS003G031082F02LogDown)) = N3.frac (-251780856717488442613554532775759851390748591175912302940666634873881167620861129490767988255314748513796289887894537876767960899430637872635560706469832603403697) (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G031082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-251780856717488442613554532775759851390748591175912302940666634873881167620861129490767988255314748513796289887894537876767960899430637872635560706469832603403697 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640) * (15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 : Int) = (47956840523393477364705175516440870955545856920118461717293040782961819779484380983974349829373229205789112214081169069280717502914483485487098179688161354187762507907314639827 : Int) * 798127882426309681666899010529864882158607370117051201323055978518932694822447145310755996677256203014068808283300068960707003131575723030076590013635483024752640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))))) + ((q11EdgeS003G031082F02LogUp - q11EdgeS003G031082F02LogDown) / q11EdgeS003G031082F02LogDown)) + ((q11EdgeS003G031082F02LogK : Rat) * L2.hi)) = N3.frac (47956840523393477364705175516440870955545856920118461717293040782961819779484380983974349829373229205789112214081169069280717502914483485487098179688161354187762507907314639827) (15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3463760253676 : Int) * 15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 ≤ (47956840521276840869391165034771096316563321690984325292422498419363082130553421348593696420269104862747339052410578394898128464398323508661987177570139191726806450357491309613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4044072548661834449558768744264022299053401086285103369600197266621412390336242276168643342586976015670285990319775054416299056584805514655006082523464193861806948363626610688 rfl
  have hInt115 : (47956840521276840869391165034771096316563321690984325292422498419363082130553421348593696420269104862747339052410578394898128464398323508661987177570139191726806450357491309613 : Int) * 1099511627776 < ((3463760253676 : Int)+1) * 15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11179008704891740716512150493442445942802360825432334399775717851003494050826766324271496364544528100656404841499760562662615645479245599047321455273233098938193051636373389311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))))) + ((q11EdgeS003G031082F02LogK : Rat) * L2.lo))) = N3.frac (3463760253676) 1099511627776 := root129_rdn_cert (3463760253676 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3463760253830 : Int)-1) * 15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 < (47956840523393477364705175516440870955545856920118461717293040782961819779484380983974349829373229205789112214081169069280717502914483485487098179688161354187762507907314639827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2179079127760295000167849181944435515661308150980288927499665944865381831529597631386682444433474371467752619736883173500165440585219528872024312718095277275590973179929034751 rfl
  have hInt119 : (47956840523393477364705175516440870955545856920118461717293040782961819779484380983974349829373229205789112214081169069280717502914483485487098179688161354187762507907314639827 : Int) * 1099511627776 ≤ (3463760253830 : Int) * 15223081253553575166070919237706468241855761911717437769375915117624906441163008600440139707131504116326690831819535617078914702064051113702327537796697292800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13044002125793280165903070055762032726194453760737148841876249172759524609633410969053457262698029744858938212082652443578749261478831584830303225078602015524409026820070965248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))))) + ((q11EdgeS003G031082F02LogUp - q11EdgeS003G031082F02LogDown) / q11EdgeS003G031082F02LogDown)) + ((q11EdgeS003G031082F02LogK : Rat) * L2.hi))) = N3.frac (3463760253830) 1099511627776 := root129_rup_cert (3463760253830 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G031082F02LogPositive.lo = N3.frac (865940063419) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G031082F02LogPositive.hi = N3.frac (1731880126915) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3463760253676 : Int) * 274877906944 = (865940063419 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))))) + ((q11EdgeS003G031082F02LogK : Rat) * L2.lo))) = q11EdgeS003G031082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3463760253830 : Int) * 549755813888 = (1731880126915 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G031082F02LogY * q11EdgeS003G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F02LogY) * q11EdgeS003G031082F02LogP6) / ((1 : Rat) - (q11EdgeS003G031082F02LogY ^ 2))))) + ((q11EdgeS003G031082F02LogUp - q11EdgeS003G031082F02LogDown) / q11EdgeS003G031082F02LogDown)) + ((q11EdgeS003G031082F02LogK : Rat) * L2.hi))) = q11EdgeS003G031082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G031082F02LogValue : QI := ⟨((865940063419 : Rat) / 274877906944), ((1731880126915 : Rat) / 549755813888)⟩
theorem q11EdgeS003G031082F02LogValue_exact : logI q11EdgeS003G031082F02LogArgument = q11EdgeS003G031082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082F02LogArgument q11EdgeS003G031082F02LogK q11EdgeS003G031082F02LogPositive q11EdgeS003G031082F02LogValue q11EdgeS003G031082F02LogK_exact q11EdgeS003G031082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F02LogArgument = N3.frac (39320425954713037126048919171427948287428841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (39320425954713037126048919171427948287428841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39320425954713037126048919171427948287428840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082F02LogPositive.lo = N3.frac (865940063419) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G031082F02LogPositive.hi = N3.frac (1731880126915) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G031082F02LogValue.lo = N3.frac (865940063419) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G031082F02LogValue.hi = N3.frac (1731880126915) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (865940063419 : Int) * 274877906944 = (865940063419 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G031082F02LogPositive.lo = q11EdgeS003G031082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1731880126915 : Int) * 549755813888 = (1731880126915 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G031082F02LogPositive.hi = q11EdgeS003G031082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082F02AtanMagnitude : Rat := ((6245520929689357890221 : Rat) / 560262680825000000000)
def q11EdgeS003G031082F02AtanReduced : Rat := ((560262680825000000000 : Rat) / 6245520929689357890221)
def q11EdgeS003G031082F02AtanRatio : Rat := ((560262680825000000000 : Rat) / 6245520929689357890221)
def q11EdgeS003G031082F02AtanDown : Rat := ((49316569355 : Rat) / 549755813888)
def q11EdgeS003G031082F02AtanUp : Rat := ((98633138711 : Rat) / 1099511627776)
def q11EdgeS003G031082F02AtanIndex : Nat := 0
theorem q11EdgeS003G031082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082F02AtanArgument = q11EdgeS003G031082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082F02AtanArgument = N3.frac (6245520929689357890221) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (6245520929689357890221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6245520929689357890221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082F02AtanMagnitude = N3.frac (6245520929689357890221) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6245520929689357890221 : Int) * 560262680825000000000 = (6245520929689357890221 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082F02AtanArgument = q11EdgeS003G031082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082F02AtanMagnitude = q11EdgeS003G031082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G031082F02AtanMagnitude = N3.frac (6245520929689357890221) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (6245520929689357890221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5685258248864357890220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (6245520929689357890221 : Int) = (560262680825000000000 : Int) * 1 * (6245520929689357890221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082F02AtanMagnitude) = N3.frac (560262680825000000000) (6245520929689357890221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082F02AtanReduced = N3.frac (560262680825000000000) (6245520929689357890221) := rfl
  have hInt14 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 6245520929689357890221 = (560262680825000000000 : Int) * 6245520929689357890221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082F02AtanMagnitude) = q11EdgeS003G031082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082F02AtanIndex_exact : atIdx q11EdgeS003G031082F02AtanReduced = q11EdgeS003G031082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G031082F02AtanReduced = N3.frac (560262680825000000000) (6245520929689357890221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6245520929689357890221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6245520929689357890220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (560262680825000000000 : Int) * 8 < (1 : Int) * 6245520929689357890221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1763419483089357890220 rfl
  have hBridge13 : q11EdgeS003G031082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G031082F02AtanIndex]
theorem q11EdgeS003G031082F02AtanRatio_exact : (q11EdgeS003G031082F02AtanReduced - (q11EdgeS003G031082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082F02AtanReduced * ((q11EdgeS003G031082F02AtanIndex : Rat) / 4)) = q11EdgeS003G031082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G031082F02AtanReduced = N3.frac (560262680825000000000) (6245520929689357890221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G031082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G031082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G031082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 1 - (0 : Int) * 6245520929689357890221) * (6245520929689357890221 : Int) = (560262680825000000000 : Int) * 6245520929689357890221 * 1 := rfl
  have hBridge16 : (q11EdgeS003G031082F02AtanReduced - ((q11EdgeS003G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (560262680825000000000) (6245520929689357890221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6245520929689357890221 * 1 := rfl
  have hBridge22 : (q11EdgeS003G031082F02AtanReduced * ((q11EdgeS003G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082F02AtanReduced * ((q11EdgeS003G031082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (560262680825000000000 : Int) * 1 * (6245520929689357890221 : Int) = (560262680825000000000 : Int) * 6245520929689357890221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082F02AtanReduced - ((q11EdgeS003G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082F02AtanReduced * ((q11EdgeS003G031082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (560262680825000000000) (6245520929689357890221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082F02AtanRatio = N3.frac (560262680825000000000) (6245520929689357890221) := rfl
  have hInt35 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6245520929689357890221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (560262680825000000000 : Int) * 6245520929689357890221 = (560262680825000000000 : Int) * 6245520929689357890221 := rfl
  have hBridge38 : ((q11EdgeS003G031082F02AtanReduced - ((q11EdgeS003G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082F02AtanReduced * ((q11EdgeS003G031082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082F02AtanDown_exact : rdn q11EdgeS003G031082F02AtanRatio = q11EdgeS003G031082F02AtanDown := by
  have hBridge1 : q11EdgeS003G031082F02AtanRatio = N3.frac (560262680825000000000) (6245520929689357890221) := rfl
  have hInt2 : 0 < (6245520929689357890221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98633138710 : Int) * 6245520929689357890221 ≤ (560262680825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1782698598199154445090 rfl
  have hInt4 : (560262680825000000000 : Int) * 1099511627776 < ((98633138710 : Int)+1) * 6245520929689357890221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4462822331490203445130 rfl
  have hBridge5 : (rdn q11EdgeS003G031082F02AtanRatio) = N3.frac (98633138710) 1099511627776 := root129_rdn_cert (98633138710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98633138710 : Int) * 549755813888 = (49316569355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082F02AtanRatio) = q11EdgeS003G031082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082F02AtanUp_exact : rup q11EdgeS003G031082F02AtanRatio = q11EdgeS003G031082F02AtanUp := by
  have hBridge1 : q11EdgeS003G031082F02AtanRatio = N3.frac (560262680825000000000) (6245520929689357890221) := rfl
  have hInt2 : 0 < (6245520929689357890221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98633138711 : Int)-1) * 6245520929689357890221 < (560262680825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1782698598199154445089 rfl
  have hInt4 : (560262680825000000000 : Int) * 1099511627776 ≤ (98633138711 : Int) * 6245520929689357890221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4462822331490203445131 rfl
  have hBridge5 : (rup q11EdgeS003G031082F02AtanRatio) = N3.frac (98633138711) 1099511627776 := root129_rup_cert (98633138711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082F02AtanUp = N3.frac (98633138711) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98633138711 : Int) * 1099511627776 = (98633138711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082F02AtanRatio) = q11EdgeS003G031082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082F02AtanH0 : Rat := ((1742892620561436507996075496186129534645350748913695412052968190063451835099135545730174514218544197708839367230333282457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G031082F02AtanH1 : Rat := ((1918141606356487392969144464948630096258166691897497872107867417761560709181740898509616840762591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G031082F02AtanH2 : Rat := ((19022355641646217824177303501321884082273103953454976417085011075108298637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G031082F02AtanH3 : Rat := ((8986814083121166798318088142001653915174507693839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G031082F02AtanH4 : Rat := ((3302656887823711504397759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G031082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082F02AtanP1 : Rat := ((2432124012946525116025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G031082F02AtanP2 : Rat := ((5915227214351109070186886779866139711800625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G031082F02AtanP3 : Rat := ((14386566150058114493810441722583869416563396343788446639792515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G031082F02AtanP4 : Rat := ((34989912997399981650226695071569533987721464630307005901892512193231819733879750390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G031082F02AtanP5 : Rat := ((85099807611886220399444403481780015659357136131761612220402767640821062528001866238937857549384367197265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G031082F02AtanP6 : Rat := ((206973285589997958518958748099736416437987246565109543095101587185055285083166032996113638974920381267590827633400549765869140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G031082F02AtanH6_exact : hsum (-q11EdgeS003G031082F02AtanDown ^ 2) 6 0 = q11EdgeS003G031082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge8 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (-2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082F02AtanH5_exact : hsum (-q11EdgeS003G031082F02AtanDown ^ 2) 5 1 = q11EdgeS003G031082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge8 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (-2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2432124012946525116025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH6)) = q11EdgeS003G031082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F02AtanDown ^ 2) 5 0 q11EdgeS003G031082F02AtanH6 q11EdgeS003G031082F02AtanH5 q11EdgeS003G031082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fa8bf32d6bc94d50 : q11EdgeS003G031082F02AtanH4 = N3.frac (3302656887823711504397759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanH4_exact : hsum (-q11EdgeS003G031082F02AtanDown ^ 2) 4 2 = q11EdgeS003G031082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge8 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (-2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F02AtanH4 = N3.frac (3302656887823711504397759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa8bf32d6bc94d50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2432124012946525116025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2432124012946525116025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH5) = N3.frac (-2432124012946525116025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2432124012946525116025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3302656887823711504397759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH5)) = N3.frac (3302656887823711504397759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3302656887823711504397759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3302656887823711504397759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH5)) = q11EdgeS003G031082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F02AtanDown ^ 2) 4 1 q11EdgeS003G031082F02AtanH5 q11EdgeS003G031082F02AtanH4 q11EdgeS003G031082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7dd1855ffcecca1a : q11EdgeS003G031082F02AtanH3 = N3.frac (8986814083121166798318088142001653915174507693839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanH3_exact : hsum (-q11EdgeS003G031082F02AtanDown ^ 2) 3 3 = q11EdgeS003G031082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge8 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (-2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F02AtanH3 = N3.frac (8986814083121166798318088142001653915174507693839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7dd1855ffcecca1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F02AtanH4 = N3.frac (3302656887823711504397759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa8bf32d6bc94d50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2432124012946525116025 : Int) * (3302656887823711504397759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8032471123399286866744537204335324135224987975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH4) = N3.frac (-8032471123399286866744537204335324135224987975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8032471123399286866744537204335324135224987975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8986814083121166798318088142001653915174507693839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH4)) = N3.frac (8986814083121166798318088142001653915174507693839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8986814083121166798318088142001653915174507693839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8986814083121166798318088142001653915174507693839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH4)) = q11EdgeS003G031082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F02AtanDown ^ 2) 3 2 q11EdgeS003G031082F02AtanH4 q11EdgeS003G031082F02AtanH3 q11EdgeS003G031082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_81bff7641a2b0c1c : q11EdgeS003G031082F02AtanH2 = N3.frac (19022355641646217824177303501321884082273103953454976417085011075108298637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanH2_exact : hsum (-q11EdgeS003G031082F02AtanDown ^ 2) 2 4 = q11EdgeS003G031082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge8 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (-2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F02AtanH2 = N3.frac (19022355641646217824177303501321884082273103953454976417085011075108298637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_81bff7641a2b0c1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F02AtanH3 = N3.frac (8986814083121166798318088142001653915174507693839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7dd1855ffcecca1a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2432124012946525116025 : Int) * (8986814083121166798318088142001653915174507693839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-21857046331444998918367949782006094384274023480267022765101214652669975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH3) = N3.frac (-21857046331444998918367949782006094384274023480267022765101214652669975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-21857046331444998918367949782006094384274023480267022765101214652669975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19022355641646217824177303501321884082273103953454976417085011075108298637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH3)) = N3.frac (19022355641646217824177303501321884082273103953454976417085011075108298637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19022355641646217824177303501321884082273103953454976417085011075108298637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19022355641646217824177303501321884082273103953454976417085011075108298637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH3)) = q11EdgeS003G031082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F02AtanDown ^ 2) 2 3 q11EdgeS003G031082F02AtanH3 q11EdgeS003G031082F02AtanH2 q11EdgeS003G031082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa3eee91f6de6cac : q11EdgeS003G031082F02AtanH1 = N3.frac (1918141606356487392969144464948630096258166691897497872107867417761560709181740898509616840762591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanH1_exact : hsum (-q11EdgeS003G031082F02AtanDown ^ 2) 1 5 = q11EdgeS003G031082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge8 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (-2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F02AtanH1 = N3.frac (1918141606356487392969144464948630096258166691897497872107867417761560709181740898509616840762591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa3eee91f6de6cac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F02AtanH2 = N3.frac (19022355641646217824177303501321884082273103953454976417085011075108298637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_81bff7641a2b0c1c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2432124012946525116025 : Int) * (19022355641646217824177303501321884082273103953454976417085011075108298637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-9252945587771314191988402727801694652867466947763025774033408046770371503133972800165354871585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH2) = N3.frac (-9252945587771314191988402727801694652867466947763025774033408046770371503133972800165354871585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-9252945587771314191988402727801694652867466947763025774033408046770371503133972800165354871585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1918141606356487392969144464948630096258166691897497872107867417761560709181740898509616840762591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH2)) = N3.frac (1918141606356487392969144464948630096258166691897497872107867417761560709181740898509616840762591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1918141606356487392969144464948630096258166691897497872107867417761560709181740898509616840762591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1918141606356487392969144464948630096258166691897497872107867417761560709181740898509616840762591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH2)) = q11EdgeS003G031082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F02AtanDown ^ 2) 1 4 q11EdgeS003G031082F02AtanH2 q11EdgeS003G031082F02AtanH1 q11EdgeS003G031082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb2e23840053f130 : q11EdgeS003G031082F02AtanH0 = N3.frac (1742892620561436507996075496186129534645350748913695412052968190063451835099135545730174514218544197708839367230333282457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanH0_exact : hsum (-q11EdgeS003G031082F02AtanDown ^ 2) 0 6 = q11EdgeS003G031082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge8 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (-2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F02AtanH0 = N3.frac (1742892620561436507996075496186129534645350748913695412052968190063451835099135545730174514218544197708839367230333282457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb2e23840053f130
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F02AtanH1 = N3.frac (1918141606356487392969144464948630096258166691897497872107867417761560709181740898509616840762591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa3eee91f6de6cac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2432124012946525116025 : Int) * (1918141606356487392969144464948630096258166691897497872107867417761560709181740898509616840762591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-4665158261051434026924490335440024837545847209988078563874519001654416910308739307271022718111580792216197395754620775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH1) = N3.frac (-4665158261051434026924490335440024837545847209988078563874519001654416910308739307271022718111580792216197395754620775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-4665158261051434026924490335440024837545847209988078563874519001654416910308739307271022718111580792216197395754620775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1742892620561436507996075496186129534645350748913695412052968190063451835099135545730174514218544197708839367230333282457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH1)) = N3.frac (1742892620561436507996075496186129534645350748913695412052968190063451835099135545730174514218544197708839367230333282457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1742892620561436507996075496186129534645350748913695412052968190063451835099135545730174514218544197708839367230333282457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1742892620561436507996075496186129534645350748913695412052968190063451835099135545730174514218544197708839367230333282457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082F02AtanDown ^ 2)) * q11EdgeS003G031082F02AtanH1)) = q11EdgeS003G031082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F02AtanDown ^ 2) 0 5 q11EdgeS003G031082F02AtanH1 q11EdgeS003G031082F02AtanH0 q11EdgeS003G031082F02AtanH1_exact hBridge33
theorem q11EdgeS003G031082F02AtanP0_exact : (q11EdgeS003G031082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_411559d5290d162b : q11EdgeS003G031082F02AtanP1 = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanP1_exact : (q11EdgeS003G031082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G031082F02AtanP1 = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_411559d5290d162b
  have hBridge2 : q11EdgeS003G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge10 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2432124012946525116025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F02AtanP0 * (q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2432124012946525116025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2432124012946525116025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F02AtanP0 * (q11EdgeS003G031082F02AtanDown ^ 2)) = q11EdgeS003G031082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02AtanDown ^ 2) 0 q11EdgeS003G031082F02AtanP0 q11EdgeS003G031082F02AtanP1 q11EdgeS003G031082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1d43139811b7d11 : q11EdgeS003G031082F02AtanP2 = N3.frac (5915227214351109070186886779866139711800625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanP2_exact : (q11EdgeS003G031082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G031082F02AtanP2 = N3.frac (5915227214351109070186886779866139711800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1d43139811b7d11
  have hBridge2 : q11EdgeS003G031082F02AtanP1 = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_411559d5290d162b
  have hBridge3 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge10 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2432124012946525116025 : Int) * (2432124012946525116025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5915227214351109070186886779866139711800625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F02AtanP1 * (q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (5915227214351109070186886779866139711800625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5915227214351109070186886779866139711800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5915227214351109070186886779866139711800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F02AtanP1 * (q11EdgeS003G031082F02AtanDown ^ 2)) = q11EdgeS003G031082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02AtanDown ^ 2) 1 q11EdgeS003G031082F02AtanP1 q11EdgeS003G031082F02AtanP2 q11EdgeS003G031082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_56f02c21140a3e74 : q11EdgeS003G031082F02AtanP3 = N3.frac (14386566150058114493810441722583869416563396343788446639792515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanP3_exact : (q11EdgeS003G031082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G031082F02AtanP3 = N3.frac (14386566150058114493810441722583869416563396343788446639792515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56f02c21140a3e74
  have hBridge2 : q11EdgeS003G031082F02AtanP2 = N3.frac (5915227214351109070186886779866139711800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1d43139811b7d11
  have hBridge3 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge10 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5915227214351109070186886779866139711800625 : Int) * (2432124012946525116025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (14386566150058114493810441722583869416563396343788446639792515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F02AtanP2 * (q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (14386566150058114493810441722583869416563396343788446639792515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14386566150058114493810441722583869416563396343788446639792515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (14386566150058114493810441722583869416563396343788446639792515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F02AtanP2 * (q11EdgeS003G031082F02AtanDown ^ 2)) = q11EdgeS003G031082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02AtanDown ^ 2) 2 q11EdgeS003G031082F02AtanP2 q11EdgeS003G031082F02AtanP3 q11EdgeS003G031082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_124a38dc2b6a648e : q11EdgeS003G031082F02AtanP4 = N3.frac (34989912997399981650226695071569533987721464630307005901892512193231819733879750390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanP4_exact : (q11EdgeS003G031082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G031082F02AtanP4 = N3.frac (34989912997399981650226695071569533987721464630307005901892512193231819733879750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_124a38dc2b6a648e
  have hBridge2 : q11EdgeS003G031082F02AtanP3 = N3.frac (14386566150058114493810441722583869416563396343788446639792515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56f02c21140a3e74
  have hBridge3 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge10 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14386566150058114493810441722583869416563396343788446639792515625 : Int) * (2432124012946525116025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (34989912997399981650226695071569533987721464630307005901892512193231819733879750390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F02AtanP3 * (q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (34989912997399981650226695071569533987721464630307005901892512193231819733879750390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34989912997399981650226695071569533987721464630307005901892512193231819733879750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (34989912997399981650226695071569533987721464630307005901892512193231819733879750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F02AtanP3 * (q11EdgeS003G031082F02AtanDown ^ 2)) = q11EdgeS003G031082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02AtanDown ^ 2) 3 q11EdgeS003G031082F02AtanP3 q11EdgeS003G031082F02AtanP4 q11EdgeS003G031082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0d11333ab024f69e : q11EdgeS003G031082F02AtanP5 = N3.frac (85099807611886220399444403481780015659357136131761612220402767640821062528001866238937857549384367197265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanP5_exact : (q11EdgeS003G031082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G031082F02AtanP5 = N3.frac (85099807611886220399444403481780015659357136131761612220402767640821062528001866238937857549384367197265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0d11333ab024f69e
  have hBridge2 : q11EdgeS003G031082F02AtanP4 = N3.frac (34989912997399981650226695071569533987721464630307005901892512193231819733879750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_124a38dc2b6a648e
  have hBridge3 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge10 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34989912997399981650226695071569533987721464630307005901892512193231819733879750390625 : Int) * (2432124012946525116025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (85099807611886220399444403481780015659357136131761612220402767640821062528001866238937857549384367197265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F02AtanP4 * (q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (85099807611886220399444403481780015659357136131761612220402767640821062528001866238937857549384367197265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85099807611886220399444403481780015659357136131761612220402767640821062528001866238937857549384367197265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (85099807611886220399444403481780015659357136131761612220402767640821062528001866238937857549384367197265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F02AtanP4 * (q11EdgeS003G031082F02AtanDown ^ 2)) = q11EdgeS003G031082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02AtanDown ^ 2) 4 q11EdgeS003G031082F02AtanP4 q11EdgeS003G031082F02AtanP5 q11EdgeS003G031082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1c3cf9e8747249a2 : q11EdgeS003G031082F02AtanP6 = N3.frac (206973285589997958518958748099736416437987246565109543095101587185055285083166032996113638974920381267590827633400549765869140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanP6_exact : (q11EdgeS003G031082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G031082F02AtanP6 = N3.frac (206973285589997958518958748099736416437987246565109543095101587185055285083166032996113638974920381267590827633400549765869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1c3cf9e8747249a2
  have hBridge2 : q11EdgeS003G031082F02AtanP5 = N3.frac (85099807611886220399444403481780015659357136131761612220402767640821062528001866238937857549384367197265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0d11333ab024f69e
  have hBridge3 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49316569355 : Int) * (49316569355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2432124012946525116025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F02AtanDown ^ 2) = (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanDown) := pow_two q11EdgeS003G031082F02AtanDown
  have hBridge10 : (q11EdgeS003G031082F02AtanDown ^ 2) = N3.frac (2432124012946525116025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85099807611886220399444403481780015659357136131761612220402767640821062528001866238937857549384367197265625 : Int) * (2432124012946525116025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (206973285589997958518958748099736416437987246565109543095101587185055285083166032996113638974920381267590827633400549765869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F02AtanP5 * (q11EdgeS003G031082F02AtanDown ^ 2)) = N3.frac (206973285589997958518958748099736416437987246565109543095101587185055285083166032996113638974920381267590827633400549765869140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206973285589997958518958748099736416437987246565109543095101587185055285083166032996113638974920381267590827633400549765869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (206973285589997958518958748099736416437987246565109543095101587185055285083166032996113638974920381267590827633400549765869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F02AtanP5 * (q11EdgeS003G031082F02AtanDown ^ 2)) = q11EdgeS003G031082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F02AtanDown ^ 2) 5 q11EdgeS003G031082F02AtanP5 q11EdgeS003G031082F02AtanP6 q11EdgeS003G031082F02AtanP5_exact hBridge19
def q11EdgeS003G031082F02AtanSeries : QI := ⟨((337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Rat) / (9009 * 2 ^ 507)), ((337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G031082F02AtanShifted : QI := ⟨((337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Rat) / (9009 * 2 ^ 507)), ((337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G031082F02AtanPositive : QI := ⟨((533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721 : Rat) / (859165191650390625 * 2 ^ 507)), ((533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G031082F02AtanValue : QI := ⟨((1628738991609 : Rat) / 1099511627776), ((407184747903 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2469504b9770e080 : q11EdgeS003G031082F02AtanSeries.lo = N3.frac (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc73bf3a07b3aaa3 : q11EdgeS003G031082F02AtanSeries.hi = N3.frac (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanSeries_exact : atser q11EdgeS003G031082F02AtanRatio = q11EdgeS003G031082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082F02AtanRatio q11EdgeS003G031082F02AtanDown q11EdgeS003G031082F02AtanUp q11EdgeS003G031082F02AtanH0 q11EdgeS003G031082F02AtanP6 q11EdgeS003G031082F02AtanSeries
    q11EdgeS003G031082F02AtanDown_exact q11EdgeS003G031082F02AtanUp_exact q11EdgeS003G031082F02AtanH0_exact q11EdgeS003G031082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F02AtanDown = N3.frac (49316569355) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082F02AtanUp = N3.frac (98633138711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082F02AtanH0 = N3.frac (1742892620561436507996075496186129534645350748913695412052968190063451835099135545730174514218544197708839367230333282457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb2e23840053f130
  have hBridge7 : q11EdgeS003G031082F02AtanP6 = N3.frac (206973285589997958518958748099736416437987246565109543095101587185055285083166032996113638974920381267590827633400549765869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1c3cf9e8747249a2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (49316569355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49316569355 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G031082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (49316569355 : Int) * (1742892620561436507996075496186129534645350748913695412052968190063451835099135545730174514218544197708839367230333282457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (85953484800235782585017469275479295184351315537103450697855508678873044276368541441547925546712268553440808750569045584055445305235 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanH0) = N3.frac (85953484800235782585017469275479295184351315537103450697855508678873044276368541441547925546712268553440808750569045584055445305235) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49316569355 : Int) * (206973285589997958518958748099736416437987246565109543095101587185055285083166032996113638974920381267590827633400549765869140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10207212393431356415608642183044625438483160101833710305221938785182358186313254609233056721968092088386185864744448727023614485487060546875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanP6) = N3.frac (10207212393431356415608642183044625438483160101833710305221938785182358186313254609233056721968092088386185864744448727023614485487060546875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10207212393431356415608642183044625438483160101833710305221938785182358186313254609233056721968092088386185864744448727023614485487060546875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10207212393431356415608642183044625438483160101833710305221938785182358186313254609233056721968092088386185864744448727023614485487060546875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanP6) / (13 : Rat)) = N3.frac (10207212393431356415608642183044625438483160101833710305221938785182358186313254609233056721968092088386185864744448727023614485487060546875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((85953484800235782585017469275479295184351315537103450697855508678873044276368541441547925546712268553440808750569045584055445305235 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10207212393431356415608642183044625438483160101833710305221938785182358186313254609233056721968092088386185864744448727023614485487060546875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanH0) - ((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanP6) / (13 : Rat))) = N3.frac (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((85953484800235782585017469275479295184351315537103450697855508678873044276368541441547925546712268553440808750569045584055445305235 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10207212393431356415608642183044625438483160101833710305221938785182358186313254609233056721968092088386185864744448727023614485487060546875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (337712007947797570010096213690519555058083448431652468442586759255395397841909202617014550870516848681787918294443806429558829715349966113554980759677786295 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanH0) + ((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanP6) / (13 : Rat))) = N3.frac (337712007947797570010096213690519555058083448431652468442586759255395397841909202617014550870516848681787918294443806429558829715349966113554980759677786295) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((98633138711 : Int) * 549755813888 - (49316569355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G031082F02AtanUp - q11EdgeS003G031082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((337712007947797570010096213690519555058083448431652468442586759255395397841909202617014550870516848681787918294443806429558829715349966113554980759677786295 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanH0) + ((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G031082F02AtanUp - q11EdgeS003G031082F02AtanDown)) = N3.frac (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G031082F02AtanSeries.lo = N3.frac (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2469504b9770e080
  have hBridge52 : q11EdgeS003G031082F02AtanSeries.hi = N3.frac (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc73bf3a07b3aaa3
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanH0) - ((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanP6) / (13 : Rat))) = q11EdgeS003G031082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanH0) + ((q11EdgeS003G031082F02AtanDown * q11EdgeS003G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G031082F02AtanUp - q11EdgeS003G031082F02AtanDown)) = q11EdgeS003G031082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_beed128d1b2f18a4 : q11EdgeS003G031082F02AtanShifted.lo = N3.frac (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aff70c714c60d038 : q11EdgeS003G031082F02AtanShifted.hi = N3.frac (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanShifted_exact : atanS q11EdgeS003G031082F02AtanReduced = q11EdgeS003G031082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082F02AtanReduced q11EdgeS003G031082F02AtanRatio q11EdgeS003G031082F02AtanIndex q11EdgeS003G031082F02AtanSeries q11EdgeS003G031082F02AtanShifted
    q11EdgeS003G031082F02AtanIndex_exact q11EdgeS003G031082F02AtanRatio_exact q11EdgeS003G031082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F02AtanSeries.lo = N3.frac (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2469504b9770e080
  have hBridge5 : q11EdgeS003G031082F02AtanSeries.hi = N3.frac (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc73bf3a07b3aaa3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G031082F02AtanSeries.lo) = N3.frac (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G031082F02AtanSeries.hi) = N3.frac (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G031082F02AtanShifted.lo = N3.frac (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_beed128d1b2f18a4
  have hBridge17 : q11EdgeS003G031082F02AtanShifted.hi = N3.frac (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aff70c714c60d038
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G031082F02AtanSeries.lo) = q11EdgeS003G031082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G031082F02AtanSeries.hi) = q11EdgeS003G031082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G031082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff1ba6ccbeea4cda : q11EdgeS003G031082F02AtanPositive.lo = N3.frac (533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5f4a845849a6fb1 : q11EdgeS003G031082F02AtanPositive.hi = N3.frac (533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F02AtanPositive_exact : atanP q11EdgeS003G031082F02AtanMagnitude = q11EdgeS003G031082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082F02AtanMagnitude q11EdgeS003G031082F02AtanReduced q11EdgeS003G031082F02AtanShifted q11EdgeS003G031082F02AtanPositive
    q11EdgeS003G031082F02AtanReduced_exact q11EdgeS003G031082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F02AtanMagnitude = N3.frac (6245520929689357890221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (6245520929689357890221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5685258248864357890220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082F02AtanShifted.lo = N3.frac (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_beed128d1b2f18a4
  have hBridge24 : q11EdgeS003G031082F02AtanShifted.hi = N3.frac (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aff70c714c60d038
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (337712007951230655055237421455719360898318633398509050555290461049595855001243305887891902978874250742639846903840642467458335607154786769425916814649022647 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082F02AtanShifted.hi) = N3.frac (533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (337712007947783422813718917830527521480017748580794730782685617732912360234752939868568320699628451665171270518809303175950293909414311383878095693759817545 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082F02AtanShifted.lo) = N3.frac (533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082F02AtanPositive.lo = N3.frac (533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff1ba6ccbeea4cda
  have hBridge46 : q11EdgeS003G031082F02AtanPositive.hi = N3.frac (533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5f4a845849a6fb1
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082F02AtanShifted.hi) = q11EdgeS003G031082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082F02AtanShifted.lo) = q11EdgeS003G031082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082F02AtanValue_exact : atanI q11EdgeS003G031082F02AtanArgument = q11EdgeS003G031082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082F02AtanArgument q11EdgeS003G031082F02AtanMagnitude q11EdgeS003G031082F02AtanPositive q11EdgeS003G031082F02AtanValue
    q11EdgeS003G031082F02AtanMagnitude_exact q11EdgeS003G031082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F02AtanArgument = N3.frac (6245520929689357890221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (6245520929689357890221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6245520929689357890221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082F02AtanPositive.lo = N3.frac (533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff1ba6ccbeea4cda
  have hBridge10 : q11EdgeS003G031082F02AtanPositive.hi = N3.frac (533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5f4a845849a6fb1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1628738991609 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359407656784399239802102402885146923366361268379732041055562171625585245982145712682251321982483218359398380760988800748275245254764014379218521107426385742201263275114496 rfl
  have hInt13 : (533256480649438529874595885017187370688974014946752943827055150468692220351223022191992876017789546130938474707756972284465822558454192128638520127475395493863309807913721 : Int) * 1099511627776 < ((1628738991609 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 577401644999467558112757987898007814299476161307640199991685005006421154203323755045800353503970993291293766662428252237917150288250098533391796048814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G031082F02AtanPositive.lo) = N3.frac (1628738991609) 1099511627776 := root129_rdn_cert (1628738991609 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1628738991612 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 906041392891258654321115640186138432577524105713260915638909054653197338953974267244846610386308492090605344214774890667825834084517065928920015390527210190240871350271 rfl
  have hInt17 : (533256480649767283561538184693755888218151502648559490787932518380992020843233286403441311484289257686327148466507920660610454717269175128494508211313973648031549352899847 : Int) * 1099511627776 ≤ (1628738991612 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359079017036507448705894045232858792748083220435326420339914947575938469797395062170052275725600880860599069183436454109845336570967747411822992888084672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G031082F02AtanPositive.hi) = N3.frac (1628738991612) 1099511627776 := root129_rup_cert (1628738991612 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082F02AtanValue.lo = N3.frac (1628738991609) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082F02AtanValue.hi = N3.frac (407184747903) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628738991609 : Int) * 1099511627776 = (1628738991609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082F02AtanPositive.lo) = q11EdgeS003G031082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628738991612 : Int) * 274877906944 = (407184747903 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082F02AtanPositive.hi) = q11EdgeS003G031082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082F02 : EV := ⟨⟨((3746087799493 : Rat) / 1099511627776), ((3746087799865 : Rat) / 1099511627776)⟩, ⟨((865940063419 : Rat) / 549755813888), ((1731880126915 : Rat) / 1099511627776)⟩, ⟨((1628738991609 : Rat) / 1099511627776), ((407184747903 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G031082F02AtU_exact : edge q11EdgeS003G031082F02U q11EdgeS003G031082Y = q11EdgeS003G031082F02 := by
  refine q11Edge082_exact q11EdgeS003G031082F02U q11EdgeS003G031082Y q11EdgeS003G031082F02LogArgument q11EdgeS003G031082F02AtanArgument q11EdgeS003G031082F02LogValue q11EdgeS003G031082F02AtanValue q11EdgeS003G031082F02
    q11EdgeS003G031082F02LogArgument_exact q11EdgeS003G031082F02AtanArgument_exact q11EdgeS003G031082F02LogValue_exact q11EdgeS003G031082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F02U = N3.frac (6245520929689357890221) (1297885322022877645000) := rfl
  have hBridge5 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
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
  have hInt17 : 0 < (1297885322022877645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1297885322022877644999 rfl
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (6245520929689357890221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6245520929689357890221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082F02LogValue.lo = N3.frac (865940063419) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G031082F02LogValue.hi = N3.frac (1731880126915) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (865940063419 : Int) * (549755813888 : Int) = (865940063419 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.lo) = N3.frac (865940063419) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1731880126915 : Int) * (1099511627776 : Int) = (1731880126915 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.hi) = N3.frac (1731880126915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082F02AtanValue.lo = N3.frac (1628738991609) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082F02AtanValue.hi = N3.frac (407184747903) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((865940063419 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (316184249531 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.lo) - (1 : Rat)) = N3.frac (316184249531) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6245520929689357890221 : Int) * (316184249531 : Int) * (713520001541976070282815733760000 : Int) = (1974735348083983041476800368736351 : Int) * 1297885322022877645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.lo) - (1 : Rat))) = N3.frac (1974735348083983041476800368736351) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (1628738991609 : Int) * (4459500009637350439267598336 : Int) = (2851630230634579750616953125 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082F02AtanValue.lo) = N3.frac (2851630230634579750616953125) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1974735348083983041476800368736351 : Int) * 4459500009637350439267598336 + (2851630230634579750616953125 : Int) * 713520001541976070282815733760000) * (713520001541976070282815733760000 : Int) = (2430996184985515801575512868736351 : Int) * 713520001541976070282815733760000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F02AtanValue.lo)) = N3.frac (2430996184985515801575512868736351) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1731880126915 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (632368499139 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.hi) - (1 : Rat)) = N3.frac (632368499139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6245520929689357890221 : Int) * (632368499139 : Int) * (1427040003083952140565631467520000 : Int) = (3949470696648871194539681295019719 : Int) * 1297885322022877645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.hi) - (1 : Rat))) = N3.frac (3949470696648871194539681295019719) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1114875002409337609816899584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (407184747903 : Int) * (1114875002409337609816899584 : Int) = (712907557659958053312421875 : Int) * 259577064404575529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082F02AtanValue.hi) = N3.frac (712907557659958053312421875) (1114875002409337609816899584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1114875002409337609816899584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3949470696648871194539681295019719 : Int) * 1114875002409337609816899584 + (712907557659958053312421875 : Int) * 1427040003083952140565631467520000) * (1427040003083952140565631467520000 : Int) = (4861992370453617502779581295019719 : Int) * 1427040003083952140565631467520000 * 1114875002409337609816899584 := rfl
  have hBridge77 : ((q11EdgeS003G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F02AtanValue.hi)) = N3.frac (4861992370453617502779581295019719) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (713520001541976070282815733760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3746087799493 : Int) * 713520001541976070282815733760000 ≤ (2430996184985515801575512868736351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47385976644877433344157208805376 rfl
  have hInt80 : (2430996184985515801575512868736351 : Int) * 1099511627776 < ((3746087799493 : Int)+1) * 713520001541976070282815733760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666134024897098636938658524954623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F02AtanValue.lo))) = N3.frac (3746087799493) 1099511627776 := root129_rdn_cert (3746087799493 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1427040003083952140565631467520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3746087799865 : Int)-1) * 1427040003083952140565631467520000 < (4861992370453617502779581295019719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1271738851481985567010943290834943 rfl
  have hInt84 : (4861992370453617502779581295019719 : Int) * 1099511627776 ≤ (3746087799865 : Int) * 1427040003083952140565631467520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155301151601966573554688176685056 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F02AtanValue.hi))) = N3.frac (3746087799865) 1099511627776 := root129_rup_cert (3746087799865 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082F02.g.lo = N3.frac (3746087799493) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3746087799493 : Int) * 1099511627776 = (3746087799493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F02AtanValue.lo))) = q11EdgeS003G031082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082F02.g.hi = N3.frac (3746087799865) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3746087799865 : Int) * 1099511627776 = (3746087799865 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F02AtanValue.hi))) = q11EdgeS003G031082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082F02.l.lo = N3.frac (865940063419) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865940063419 : Int) * 549755813888 = (865940063419 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.lo) = q11EdgeS003G031082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082F02.l.hi = N3.frac (1731880126915) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1731880126915 : Int) * 1099511627776 = (1731880126915 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F02LogValue.hi) = q11EdgeS003G031082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082F02.a.lo = N3.frac (1628738991609) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1628738991609 : Int) * 1099511627776 = (1628738991609 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082F02AtanValue.lo = q11EdgeS003G031082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082F02.a.hi = N3.frac (407184747903) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (407184747903 : Int) * 274877906944 = (407184747903 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G031082F02AtanValue.hi = q11EdgeS003G031082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082F02_exact : edge (q11EdgeS003G031082X + frequencyEdge 2) q11EdgeS003G031082Y = q11EdgeS003G031082F02 := by
  rw [q11EdgeS003G031082F02U_exact]
  exact q11EdgeS003G031082F02AtU_exact

end Li2Lean.P0.Q11Data
end
