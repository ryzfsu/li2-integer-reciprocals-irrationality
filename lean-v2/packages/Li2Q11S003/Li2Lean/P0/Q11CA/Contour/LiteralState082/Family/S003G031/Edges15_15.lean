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
def q11EdgeS003G031082E2U : Rat := ((405036980586408487721 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082E2LogArgument : Rat := ((477949227167770468850261759631230207773841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082E2AtanArgument : Rat := ((405036980586408487721 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082E2U_exact : q11EdgeS003G031082X - 2 = q11EdgeS003G031082E2U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 1 - (2 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (405036980586408487721 : Int) * 1297885322022877645000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082X - (2 : Rat)) = N3.frac (405036980586408487721) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082E2U = N3.frac (405036980586408487721) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (405036980586408487721 : Int) * 1297885322022877645000 = (405036980586408487721 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X - (2 : Rat)) = q11EdgeS003G031082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082E2LogArgument_exact : q11EdgeS003G031082E2U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082E2LogArgument := by
  have hBridge1 : q11EdgeS003G031082E2U = N3.frac (405036980586408487721) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (405036980586408487721 : Int) * (405036980586408487721 : Int) * (1684506309122428803295376766640746025000000 : Int) = (164054955642554646169636759631230207773841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082E2U * q11EdgeS003G031082E2U) = N3.frac (164054955642554646169636759631230207773841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2U ^ 2) = (q11EdgeS003G031082E2U * q11EdgeS003G031082E2U) := pow_two q11EdgeS003G031082E2U
  have hBridge8 : (q11EdgeS003G031082E2U ^ 2) = N3.frac (164054955642554646169636759631230207773841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((164054955642554646169636759631230207773841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (477949227167770468850261759631230207773841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082E2U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (477949227167770468850261759631230207773841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082E2LogArgument = N3.frac (477949227167770468850261759631230207773841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (477949227167770468850261759631230207773841 : Int) * 1684506309122428803295376766640746025000000 = (477949227167770468850261759631230207773841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082E2U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082E2AtanArgument_exact : q11EdgeS003G031082E2U / q11EdgeS003G031082Y = q11EdgeS003G031082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G031082E2U = N3.frac (405036980586408487721) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (405036980586408487721 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (405036980586408487721 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082E2U / q11EdgeS003G031082Y) = N3.frac (405036980586408487721) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082E2AtanArgument = N3.frac (405036980586408487721) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405036980586408487721 : Int) * 560262680825000000000 = (405036980586408487721 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082E2U / q11EdgeS003G031082Y) = q11EdgeS003G031082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082E2LogK : Int := -2
def q11EdgeS003G031082E2LogDown : Rat := ((623934419137 : Rat) / 549755813888)
def q11EdgeS003G031082E2LogUp : Rat := ((1247868838275 : Rat) / 1099511627776)
def q11EdgeS003G031082E2LogY : Rat := ((74178605249 : Rat) / 1173690233025)
theorem q11EdgeS003G031082E2LogK_exact : logRed q11EdgeS003G031082E2LogArgument = q11EdgeS003G031082E2LogK := by
  have hBridge1 : q11EdgeS003G031082E2LogArgument = N3.frac (477949227167770468850261759631230207773841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (131995487169482841656800297446147519427761 : Int) * 477949227167770468850261759631230207773841 + (-37451412761495662217827189320401674581281 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082E2LogArgument.num = (477949227167770468850261759631230207773841 : Int) ∧ q11EdgeS003G031082E2LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (131995487169482841656800297446147519427761) (-37451412761495662217827189320401674581281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 477949227167770468850261759631230207773841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (477949227167770468850261759631230207773841 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 477949227167770468850261759631230207773841 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1684506309122428803295376766640746025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1684506309122428803295376766640746025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1684506309122428803295376766640746025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (477949227167770468850261759631230207773841 : Int) * 4 * (421126577280607200823844191660186506250000 : Int) = (477949227167770468850261759631230207773841 : Int) * 1684506309122428803295376766640746025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G031082E2LogArgument / pow2z (-2 : Int)) = N3.frac (477949227167770468850261759631230207773841) (421126577280607200823844191660186506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (421126577280607200823844191660186506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421126577280607200823844191660186506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (477949227167770468850261759631230207773841 : Int) * 3 ≤ (4 : Int) * 421126577280607200823844191660186506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250658627619117396744591487747055401678477 rfl
  have hBridge43 : (q11EdgeS003G031082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (421126577280607200823844191660186506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421126577280607200823844191660186506249999 rfl
  have hInt46 : (2 : Int) * 421126577280607200823844191660186506250000 ≤ (477949227167770468850261759631230207773841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591594526942097004903096895573317610821523 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (138 : Int) - 140 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G031082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 477949227167770468850261759631230207773841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G031082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G031082E2LogDown_exact : rdn (q11EdgeS003G031082E2LogArgument / pow2z q11EdgeS003G031082E2LogK) = q11EdgeS003G031082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G031082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G031082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G031082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G031082E2LogArgument = N3.frac (477949227167770468850261759631230207773841) (1684506309122428803295376766640746025000000) := rfl
  have hInt11 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (477949227167770468850261759631230207773841 : Int) * 4 * (421126577280607200823844191660186506250000 : Int) = (477949227167770468850261759631230207773841 : Int) * 1684506309122428803295376766640746025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082E2LogArgument / pow2z q11EdgeS003G031082E2LogK) = N3.frac (477949227167770468850261759631230207773841) (421126577280607200823844191660186506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (421126577280607200823844191660186506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1247868838274 : Int) * 421126577280607200823844191660186506250000 ≤ (477949227167770468850261759631230207773841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59320648924543370040436302440266969307616 rfl
  have hInt19 : (477949227167770468850261759631230207773841 : Int) * 1099511627776 < ((1247868838274 : Int)+1) * 421126577280607200823844191660186506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361805928356063830783407889219919536942383 rfl
  have hBridge20 : (rdn (q11EdgeS003G031082E2LogArgument / pow2z q11EdgeS003G031082E2LogK)) = N3.frac (1247868838274) 1099511627776 := root129_rdn_cert (1247868838274 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G031082E2LogDown = N3.frac (623934419137) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1247868838274 : Int) * 549755813888 = (623934419137 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G031082E2LogArgument / pow2z q11EdgeS003G031082E2LogK)) = q11EdgeS003G031082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G031082E2LogUp_exact : rup (q11EdgeS003G031082E2LogArgument / pow2z q11EdgeS003G031082E2LogK) = q11EdgeS003G031082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G031082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G031082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G031082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G031082E2LogArgument = N3.frac (477949227167770468850261759631230207773841) (1684506309122428803295376766640746025000000) := rfl
  have hInt18 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (477949227167770468850261759631230207773841 : Int) * 4 * (421126577280607200823844191660186506250000 : Int) = (477949227167770468850261759631230207773841 : Int) * 1684506309122428803295376766640746025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G031082E2LogArgument / pow2z q11EdgeS003G031082E2LogK) = N3.frac (477949227167770468850261759631230207773841) (421126577280607200823844191660186506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (421126577280607200823844191660186506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1247868838275 : Int)-1) * 421126577280607200823844191660186506250000 < (477949227167770468850261759631230207773841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59320648924543370040436302440266969307615 rfl
  have hInt26 : (477949227167770468850261759631230207773841 : Int) * 1099511627776 ≤ (1247868838275 : Int) * 421126577280607200823844191660186506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361805928356063830783407889219919536942384 rfl
  have hBridge27 : (rup (q11EdgeS003G031082E2LogArgument / pow2z q11EdgeS003G031082E2LogK)) = N3.frac (1247868838275) 1099511627776 := root129_rup_cert (1247868838275 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G031082E2LogUp = N3.frac (1247868838275) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1247868838275 : Int) * 1099511627776 = (1247868838275 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G031082E2LogArgument / pow2z q11EdgeS003G031082E2LogK)) = q11EdgeS003G031082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G031082E2LogY_exact : logCoordinate q11EdgeS003G031082E2LogDown = q11EdgeS003G031082E2LogY := by
  have hBridge1 : q11EdgeS003G031082E2LogDown = N3.frac (623934419137) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((623934419137 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (74178605249 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082E2LogDown - (1 : Rat)) = N3.frac (74178605249) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((623934419137 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1173690233025 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082E2LogDown + (1 : Rat)) = N3.frac (1173690233025) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74178605249 : Int) * 549755813888 * (1173690233025 : Int) = (74178605249 : Int) * 549755813888 * (1173690233025 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082E2LogDown - (1 : Rat)) / (q11EdgeS003G031082E2LogDown + (1 : Rat))) = N3.frac (74178605249) (1173690233025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082E2LogDown = ((q11EdgeS003G031082E2LogDown - (1 : Rat)) / (q11EdgeS003G031082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082E2LogDown = N3.frac (74178605249) (1173690233025) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt23 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74178605249 : Int) * 1173690233025 = (74178605249 : Int) * 1173690233025 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082E2LogDown = q11EdgeS003G031082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082E2LogH0 : Rat := ((18213171898776850513470397892910880768800029288228644216895763743541232418443834408789896265679606541615836148488595157292 : Rat) / 18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625)
def q11EdgeS003G031082E2LogH1 : Rat := ((4411849321194463872673603289178355075613315894983457860614643963170953238763558631219031509107667 : Rat) / 13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625)
def q11EdgeS003G031082E2LogH2 : Rat := ((1922487643620751453743790507710563306797143746911245913637442234355901792 : Rat) / 9585005664860262628303723838037143711677531156891168928701584564697265625)
def q11EdgeS003G031082E2LogH3 : Rat := ((6979702953814161756728130096564675868757245652669 : Rat) / 48706108597649011471538033163117599082365030859375)
def q11EdgeS003G031082E2LogH4 : Rat := ((563057725310046279271292 : Rat) / 5051012131360355602385625)
def q11EdgeS003G031082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082E2LogP1 : Rat := ((5502465476686970352001 : Rat) / 1377548763098278800650625)
def q11EdgeS003G031082E2LogP2 : Rat := ((30277126322131967866314068299480377844704001 : Rat) / 1897640594713597849540442850511075288923312890625)
def q11EdgeS003G031082E2LogP3 : Rat := ((166598842320821496027428284672893404240031445594938265280623056001 : Rat) / 2614092454052798898628288319464675557730235770061227889645886699462890625)
def q11EdgeS003G031082E2LogP4 : Rat := ((916704378326336463201689124375945741731406261594445673133621438378811059301603305408001 : Rat) / 3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625)
def q11EdgeS003G031082E2LogP5 : Rat := ((5044134194068457779786940067137737249956592335008163224499604531111944571965032623643303704613275553891760001 : Rat) / 4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625)
def q11EdgeS003G031082E2LogP6 : Rat := ((27755174262637943556680737242377962515349633753141974279332927713639599410286456609349399710945139567588916081214856089340382112001 : Rat) / 6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625)
theorem q11EdgeS003G031082E2LogH6_exact : hsum (q11EdgeS003G031082E2LogY ^ 2) 6 0 = q11EdgeS003G031082E2LogH6 := by
  have hBridge1 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt2 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge6 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge8 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082E2LogH5_exact : hsum (q11EdgeS003G031082E2LogY ^ 2) 5 1 = q11EdgeS003G031082E2LogH5 := by
  have hBridge1 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt2 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge6 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge8 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5502465476686970352001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1377548763098278800650625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH6)) = q11EdgeS003G031082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 5 0 q11EdgeS003G031082E2LogH6 q11EdgeS003G031082E2LogH5 q11EdgeS003G031082E2LogH6_exact hBridge32
theorem q11EdgeS003G031082E2LogH4_exact : hsum (q11EdgeS003G031082E2LogY ^ 2) 4 2 = q11EdgeS003G031082E2LogH4 := by
  have hBridge1 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt2 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge6 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge8 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E2LogH4 = N3.frac (563057725310046279271292) (5051012131360355602385625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15153036394081066807156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5502465476686970352001 : Int) * (1 : Int) * (15153036394081066807156875 : Int) = (5502465476686970352001 : Int) * 1377548763098278800650625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH5) = N3.frac (5502465476686970352001) (15153036394081066807156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15153036394081066807156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5051012131360355602385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15153036394081066807156875 + (5502465476686970352001 : Int) * 9) * (5051012131360355602385625 : Int) = (563057725310046279271292 : Int) * 9 * 15153036394081066807156875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH5)) = N3.frac (563057725310046279271292) (5051012131360355602385625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5051012131360355602385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5051012131360355602385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (563057725310046279271292 : Int) * 5051012131360355602385625 = (563057725310046279271292 : Int) * 5051012131360355602385625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH5)) = q11EdgeS003G031082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 4 1 q11EdgeS003G031082E2LogH5 q11EdgeS003G031082E2LogH4 q11EdgeS003G031082E2LogH5_exact hBridge32
theorem q11EdgeS003G031082E2LogH3_exact : hsum (q11EdgeS003G031082E2LogY ^ 2) 3 3 = q11EdgeS003G031082E2LogH3 := by
  have hBridge1 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt2 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge6 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge8 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E2LogH3 = N3.frac (6979702953814161756728130096564675868757245652669) (48706108597649011471538033163117599082365030859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E2LogH4 = N3.frac (563057725310046279271292) (5051012131360355602385625) := rfl
  have hInt19 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5051012131360355602385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6958015513949858781648290451873942726052147265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5502465476686970352001 : Int) * (563057725310046279271292 : Int) * (6958015513949858781648290451873942726052147265625 : Int) = (3098205694900425011405663527247591815014055292 : Int) * 1377548763098278800650625 * 5051012131360355602385625 := rfl
  have hBridge23 : ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH4) = N3.frac (3098205694900425011405663527247591815014055292) (6958015513949858781648290451873942726052147265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6958015513949858781648290451873942726052147265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48706108597649011471538033163117599082365030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6958015513949858781648290451873942726052147265625 + (3098205694900425011405663527247591815014055292 : Int) * 7) * (48706108597649011471538033163117599082365030859375 : Int) = (6979702953814161756728130096564675868757245652669 : Int) * 7 * 6958015513949858781648290451873942726052147265625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH4)) = N3.frac (6979702953814161756728130096564675868757245652669) (48706108597649011471538033163117599082365030859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48706108597649011471538033163117599082365030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48706108597649011471538033163117599082365030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6979702953814161756728130096564675868757245652669 : Int) * 48706108597649011471538033163117599082365030859375 = (6979702953814161756728130096564675868757245652669 : Int) * 48706108597649011471538033163117599082365030859375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH4)) = q11EdgeS003G031082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 3 2 q11EdgeS003G031082E2LogH4 q11EdgeS003G031082E2LogH3 q11EdgeS003G031082E2LogH4_exact hBridge32
theorem q11EdgeS003G031082E2LogH2_exact : hsum (q11EdgeS003G031082E2LogY ^ 2) 2 4 = q11EdgeS003G031082E2LogH2 := by
  have hBridge1 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt2 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge6 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge8 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E2LogH2 = N3.frac (1922487643620751453743790507710563306797143746911245913637442234355901792) (9585005664860262628303723838037143711677531156891168928701584564697265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E2LogH3 = N3.frac (6979702953814161756728130096564675868757245652669) (48706108597649011471538033163117599082365030859375) := rfl
  have hInt19 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48706108597649011471538033163117599082365030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9585005664860262628303723838037143711677531156891168928701584564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5502465476686970352001 : Int) * (6979702953814161756728130096564675868757245652669 : Int) * (9585005664860262628303723838037143711677531156891168928701584564697265625 : Int) = (5486510648698928083045740103134564461637515533012127897125321416448667 : Int) * 1377548763098278800650625 * 48706108597649011471538033163117599082365030859375 := rfl
  have hBridge23 : ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH3) = N3.frac (5486510648698928083045740103134564461637515533012127897125321416448667) (9585005664860262628303723838037143711677531156891168928701584564697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9585005664860262628303723838037143711677531156891168928701584564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9585005664860262628303723838037143711677531156891168928701584564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9585005664860262628303723838037143711677531156891168928701584564697265625 + (5486510648698928083045740103134564461637515533012127897125321416448667 : Int) * 5) * (9585005664860262628303723838037143711677531156891168928701584564697265625 : Int) = (1922487643620751453743790507710563306797143746911245913637442234355901792 : Int) * 5 * 9585005664860262628303723838037143711677531156891168928701584564697265625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH3)) = N3.frac (1922487643620751453743790507710563306797143746911245913637442234355901792) (9585005664860262628303723838037143711677531156891168928701584564697265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9585005664860262628303723838037143711677531156891168928701584564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9585005664860262628303723838037143711677531156891168928701584564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1922487643620751453743790507710563306797143746911245913637442234355901792 : Int) * 9585005664860262628303723838037143711677531156891168928701584564697265625 = (1922487643620751453743790507710563306797143746911245913637442234355901792 : Int) * 9585005664860262628303723838037143711677531156891168928701584564697265625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH3)) = q11EdgeS003G031082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 2 3 q11EdgeS003G031082E2LogH3 q11EdgeS003G031082E2LogH2 q11EdgeS003G031082E2LogH3_exact hBridge32
theorem q11EdgeS003G031082E2LogH1_exact : hsum (q11EdgeS003G031082E2LogY ^ 2) 1 5 = q11EdgeS003G031082E2LogH1 := by
  have hBridge1 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt2 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge6 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge8 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E2LogH1 = N3.frac (4411849321194463872673603289178355075613315894983457860614643963170953238763558631219031509107667) (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E2LogH2 = N3.frac (1922487643620751453743790507710563306797143746911245913637442234355901792) (9585005664860262628303723838037143711677531156891168928701584564697265625) := rfl
  have hInt19 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9585005664860262628303723838037143711677531156891168928701584564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5502465476686970352001 : Int) * (1922487643620751453743790507710563306797143746911245913637442234355901792 : Int) * (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 : Int) = (10578421888380468524657738886380390630513607782284840671653118137284637245355310781562026685792 : Int) * 1377548763098278800650625 * 9585005664860262628303723838037143711677531156891168928701584564697265625 := rfl
  have hBridge23 : ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH2) = N3.frac (10578421888380468524657738886380390630513607782284840671653118137284637245355310781562026685792) (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 + (10578421888380468524657738886380390630513607782284840671653118137284637245355310781562026685792 : Int) * 3) * (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 : Int) = (4411849321194463872673603289178355075613315894983457860614643963170953238763558631219031509107667 : Int) * 3 * 13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH2)) = N3.frac (4411849321194463872673603289178355075613315894983457860614643963170953238763558631219031509107667) (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4411849321194463872673603289178355075613315894983457860614643963170953238763558631219031509107667 : Int) * 13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 = (4411849321194463872673603289178355075613315894983457860614643963170953238763558631219031509107667 : Int) * 13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH2)) = q11EdgeS003G031082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 1 4 q11EdgeS003G031082E2LogH2 q11EdgeS003G031082E2LogH1 q11EdgeS003G031082E2LogH2_exact hBridge32
theorem q11EdgeS003G031082E2LogH0_exact : hsum (q11EdgeS003G031082E2LogY ^ 2) 0 6 = q11EdgeS003G031082E2LogH0 := by
  have hBridge1 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt2 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge6 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge8 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E2LogH0 = N3.frac (18213171898776850513470397892910880768800029288228644216895763743541232418443834408789896265679606541615836148488595157292) (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E2LogH1 = N3.frac (4411849321194463872673603289178355075613315894983457860614643963170953238763558631219031509107667) (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625) := rfl
  have hInt19 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5502465476686970352001 : Int) * (4411849321194463872673603289178355075613315894983457860614643963170953238763558631219031509107667 : Int) * (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 : Int) = (24276048578217382222872095671607006106579526218392763060472492943958578039901705721756649543921057057946496236397891667 : Int) * 1377548763098278800650625 * 13203812697918250212446836650875924054948406861603519059828972535101005804554609961312408447265625 := rfl
  have hBridge23 : ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH1) = N3.frac (24276048578217382222872095671607006106579526218392763060472492943958578039901705721756649543921057057946496236397891667) (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 + (24276048578217382222872095671607006106579526218392763060472492943958578039901705721756649543921057057946496236397891667 : Int) * 1) * (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 : Int) = (18213171898776850513470397892910880768800029288228644216895763743541232418443834408789896265679606541615836148488595157292 : Int) * 1 * 18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH1)) = N3.frac (18213171898776850513470397892910880768800029288228644216895763743541232418443834408789896265679606541615836148488595157292) (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18213171898776850513470397892910880768800029288228644216895763743541232418443834408789896265679606541615836148488595157292 : Int) * 18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 = (18213171898776850513470397892910880768800029288228644216895763743541232418443834408789896265679606541615836148488595157292 : Int) * 18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082E2LogY ^ 2) * q11EdgeS003G031082E2LogH1)) = q11EdgeS003G031082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 0 5 q11EdgeS003G031082E2LogH1 q11EdgeS003G031082E2LogH0 q11EdgeS003G031082E2LogH1_exact hBridge32
theorem q11EdgeS003G031082E2LogP0_exact : (q11EdgeS003G031082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082E2LogP0 := by
  have hBridge1 : q11EdgeS003G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082E2LogP1_exact : (q11EdgeS003G031082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082E2LogP1 := by
  have hBridge1 : q11EdgeS003G031082E2LogP1 = N3.frac (5502465476686970352001) (1377548763098278800650625) := rfl
  have hBridge2 : q11EdgeS003G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt4 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge8 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge10 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5502465476686970352001 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1 * 1377548763098278800650625 := rfl
  have hBridge15 : (q11EdgeS003G031082E2LogP0 * (q11EdgeS003G031082E2LogY ^ 2)) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5502465476686970352001 : Int) * 1377548763098278800650625 = (5502465476686970352001 : Int) * 1377548763098278800650625 := rfl
  have hBridge19 : (q11EdgeS003G031082E2LogP0 * (q11EdgeS003G031082E2LogY ^ 2)) = q11EdgeS003G031082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 0 q11EdgeS003G031082E2LogP0 q11EdgeS003G031082E2LogP1 q11EdgeS003G031082E2LogP0_exact hBridge19
theorem q11EdgeS003G031082E2LogP2_exact : (q11EdgeS003G031082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082E2LogP2 := by
  have hBridge1 : q11EdgeS003G031082E2LogP2 = N3.frac (30277126322131967866314068299480377844704001) (1897640594713597849540442850511075288923312890625) := rfl
  have hBridge2 : q11EdgeS003G031082E2LogP1 = N3.frac (5502465476686970352001) (1377548763098278800650625) := rfl
  have hBridge3 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt4 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge8 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge10 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge9.trans hBridge8
  have hInt11 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1897640594713597849540442850511075288923312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5502465476686970352001 : Int) * (5502465476686970352001 : Int) * (1897640594713597849540442850511075288923312890625 : Int) = (30277126322131967866314068299480377844704001 : Int) * 1377548763098278800650625 * 1377548763098278800650625 := rfl
  have hBridge15 : (q11EdgeS003G031082E2LogP1 * (q11EdgeS003G031082E2LogY ^ 2)) = N3.frac (30277126322131967866314068299480377844704001) (1897640594713597849540442850511075288923312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1897640594713597849540442850511075288923312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1897640594713597849540442850511075288923312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30277126322131967866314068299480377844704001 : Int) * 1897640594713597849540442850511075288923312890625 = (30277126322131967866314068299480377844704001 : Int) * 1897640594713597849540442850511075288923312890625 := rfl
  have hBridge19 : (q11EdgeS003G031082E2LogP1 * (q11EdgeS003G031082E2LogY ^ 2)) = q11EdgeS003G031082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 1 q11EdgeS003G031082E2LogP1 q11EdgeS003G031082E2LogP2 q11EdgeS003G031082E2LogP1_exact hBridge19
theorem q11EdgeS003G031082E2LogP3_exact : (q11EdgeS003G031082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082E2LogP3 := by
  have hBridge1 : q11EdgeS003G031082E2LogP3 = N3.frac (166598842320821496027428284672893404240031445594938265280623056001) (2614092454052798898628288319464675557730235770061227889645886699462890625) := rfl
  have hBridge2 : q11EdgeS003G031082E2LogP2 = N3.frac (30277126322131967866314068299480377844704001) (1897640594713597849540442850511075288923312890625) := rfl
  have hBridge3 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt4 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge8 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge10 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge9.trans hBridge8
  have hInt11 : (1897640594713597849540442850511075288923312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2614092454052798898628288319464675557730235770061227889645886699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30277126322131967866314068299480377844704001 : Int) * (5502465476686970352001 : Int) * (2614092454052798898628288319464675557730235770061227889645886699462890625 : Int) = (166598842320821496027428284672893404240031445594938265280623056001 : Int) * 1897640594713597849540442850511075288923312890625 * 1377548763098278800650625 := rfl
  have hBridge15 : (q11EdgeS003G031082E2LogP2 * (q11EdgeS003G031082E2LogY ^ 2)) = N3.frac (166598842320821496027428284672893404240031445594938265280623056001) (2614092454052798898628288319464675557730235770061227889645886699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2614092454052798898628288319464675557730235770061227889645886699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2614092454052798898628288319464675557730235770061227889645886699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166598842320821496027428284672893404240031445594938265280623056001 : Int) * 2614092454052798898628288319464675557730235770061227889645886699462890625 = (166598842320821496027428284672893404240031445594938265280623056001 : Int) * 2614092454052798898628288319464675557730235770061227889645886699462890625 := rfl
  have hBridge19 : (q11EdgeS003G031082E2LogP2 * (q11EdgeS003G031082E2LogY ^ 2)) = q11EdgeS003G031082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 2 q11EdgeS003G031082E2LogP2 q11EdgeS003G031082E2LogP3 q11EdgeS003G031082E2LogP2_exact hBridge19
theorem q11EdgeS003G031082E2LogP4_exact : (q11EdgeS003G031082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082E2LogP4 := by
  have hBridge1 : q11EdgeS003G031082E2LogP4 = N3.frac (916704378326336463201689124375945741731406261594445673133621438378811059301603305408001) (3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625) := rfl
  have hBridge2 : q11EdgeS003G031082E2LogP3 = N3.frac (166598842320821496027428284672893404240031445594938265280623056001) (2614092454052798898628288319464675557730235770061227889645886699462890625) := rfl
  have hBridge3 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt4 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge8 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge10 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge9.trans hBridge8
  have hInt11 : (2614092454052798898628288319464675557730235770061227889645886699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166598842320821496027428284672893404240031445594938265280623056001 : Int) * (5502465476686970352001 : Int) * (3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625 : Int) = (916704378326336463201689124375945741731406261594445673133621438378811059301603305408001 : Int) * 2614092454052798898628288319464675557730235770061227889645886699462890625 * 1377548763098278800650625 := rfl
  have hBridge15 : (q11EdgeS003G031082E2LogP3 * (q11EdgeS003G031082E2LogY ^ 2)) = N3.frac (916704378326336463201689124375945741731406261594445673133621438378811059301603305408001) (3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (916704378326336463201689124375945741731406261594445673133621438378811059301603305408001 : Int) * 3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625 = (916704378326336463201689124375945741731406261594445673133621438378811059301603305408001 : Int) * 3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625 := rfl
  have hBridge19 : (q11EdgeS003G031082E2LogP3 * (q11EdgeS003G031082E2LogY ^ 2)) = q11EdgeS003G031082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 3 q11EdgeS003G031082E2LogP3 q11EdgeS003G031082E2LogP4 q11EdgeS003G031082E2LogP3_exact hBridge19
theorem q11EdgeS003G031082E2LogP5_exact : (q11EdgeS003G031082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082E2LogP5 := by
  have hBridge1 : q11EdgeS003G031082E2LogP5 = N3.frac (5044134194068457779786940067137737249956592335008163224499604531111944571965032623643303704613275553891760001) (4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625) := rfl
  have hBridge2 : q11EdgeS003G031082E2LogP4 = N3.frac (916704378326336463201689124375945741731406261594445673133621438378811059301603305408001) (3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625) := rfl
  have hBridge3 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt4 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge8 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge10 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge9.trans hBridge8
  have hInt11 : (3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916704378326336463201689124375945741731406261594445673133621438378811059301603305408001 : Int) * (5502465476686970352001 : Int) * (4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625 : Int) = (5044134194068457779786940067137737249956592335008163224499604531111944571965032623643303704613275553891760001 : Int) * 3601039826704977330667319086602524742258656416800959743589719782300274310333075443994293212890625 * 1377548763098278800650625 := rfl
  have hBridge15 : (q11EdgeS003G031082E2LogP4 * (q11EdgeS003G031082E2LogY ^ 2)) = N3.frac (5044134194068457779786940067137737249956592335008163224499604531111944571965032623643303704613275553891760001) (4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5044134194068457779786940067137737249956592335008163224499604531111944571965032623643303704613275553891760001 : Int) * 4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625 = (5044134194068457779786940067137737249956592335008163224499604531111944571965032623643303704613275553891760001 : Int) * 4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625 := rfl
  have hBridge19 : (q11EdgeS003G031082E2LogP4 * (q11EdgeS003G031082E2LogY ^ 2)) = q11EdgeS003G031082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 4 q11EdgeS003G031082E2LogP4 q11EdgeS003G031082E2LogP5 q11EdgeS003G031082E2LogP4_exact hBridge19
theorem q11EdgeS003G031082E2LogP6_exact : (q11EdgeS003G031082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082E2LogP6 := by
  have hBridge1 : q11EdgeS003G031082E2LogP6 = N3.frac (27755174262637943556680737242377962515349633753141974279332927713639599410286456609349399710945139567588916081214856089340382112001) (6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625) := rfl
  have hBridge2 : q11EdgeS003G031082E2LogP5 = N3.frac (5044134194068457779786940067137737249956592335008163224499604531111944571965032623643303704613275553891760001) (4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625) := rfl
  have hBridge3 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hInt4 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge8 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge10 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge9.trans hBridge8
  have hInt11 : (4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5044134194068457779786940067137737249956592335008163224499604531111944571965032623643303704613275553891760001 : Int) * (5502465476686970352001 : Int) * (6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625 : Int) = (27755174262637943556680737242377962515349633753141974279332927713639599410286456609349399710945139567588916081214856089340382112001 : Int) * 4960607959145081763067507035610711026189122662366432214682352159253801956473799828109492622582459677606697177886962890625 * 1377548763098278800650625 := rfl
  have hBridge15 : (q11EdgeS003G031082E2LogP5 * (q11EdgeS003G031082E2LogY ^ 2)) = N3.frac (27755174262637943556680737242377962515349633753141974279332927713639599410286456609349399710945139567588916081214856089340382112001) (6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27755174262637943556680737242377962515349633753141974279332927713639599410286456609349399710945139567588916081214856089340382112001 : Int) * 6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625 = (27755174262637943556680737242377962515349633753141974279332927713639599410286456609349399710945139567588916081214856089340382112001 : Int) * 6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625 := rfl
  have hBridge19 : (q11EdgeS003G031082E2LogP5 * (q11EdgeS003G031082E2LogY ^ 2)) = q11EdgeS003G031082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2LogY ^ 2) 5 q11EdgeS003G031082E2LogP5 q11EdgeS003G031082E2LogP6 q11EdgeS003G031082E2LogP5_exact hBridge19
def q11EdgeS003G031082E2LogPositive : QI := ⟨((-1385080416903 : Rat) / 1099511627776), ((-1385080416901 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082E2LogPositive_exact : logPos q11EdgeS003G031082E2LogArgument q11EdgeS003G031082E2LogK = q11EdgeS003G031082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082E2LogArgument q11EdgeS003G031082E2LogK q11EdgeS003G031082E2LogDown q11EdgeS003G031082E2LogUp q11EdgeS003G031082E2LogY q11EdgeS003G031082E2LogH0 q11EdgeS003G031082E2LogP6 q11EdgeS003G031082E2LogPositive
    q11EdgeS003G031082E2LogDown_exact q11EdgeS003G031082E2LogUp_exact q11EdgeS003G031082E2LogY_exact q11EdgeS003G031082E2LogH0_exact q11EdgeS003G031082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E2LogDown = N3.frac (623934419137) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082E2LogUp = N3.frac (1247868838275) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082E2LogY = N3.frac (74178605249) (1173690233025) := rfl
  have hBridge7 : q11EdgeS003G031082E2LogH0 = N3.frac (18213171898776850513470397892910880768800029288228644216895763743541232418443834408789896265679606541615836148488595157292) (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625) := rfl
  have hBridge8 : q11EdgeS003G031082E2LogP6 = N3.frac (27755174262637943556680737242377962515349633753141974279332927713639599410286456609349399710945139567588916081214856089340382112001) (6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (623934419137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623934419136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1173690233025 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1173690233024 rfl
  have hInt15 : (0 : Int) * 1173690233025 ≤ (74178605249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74178605249 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G031082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74178605249 : Int) * (18213171898776850513470397892910880768800029288228644216895763743541232418443834408789896265679606541615836148488595157292 : Int) * (21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 : Int) = (1351027688611547780178203602345197600085723007991151041819577594912511552922706779487549010871506760360159200265800048151336331825708 : Int) * 1173690233025 * 18188895850198633131247525797239273762693449762010251453835291250597273840403932703068139616135685484557889652252197265625 := rfl
  have hBridge21 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0) = N3.frac (1351027688611547780178203602345197600085723007991151041819577594912511552922706779487549010871506760360159200265800048151336331825708) (21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1351027688611547780178203602345197600085723007991151041819577594912511552922706779487549010871506760360159200265800048151336331825708 : Int) * (21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 : Int) = (2702055377223095560356407204690395200171446015982302083639155189825023105845413558975098021743013520720318400531600096302672663651416 : Int) * 1 * 21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) = N3.frac (2702055377223095560356407204690395200171446015982302083639155189825023105845413558975098021743013520720318400531600096302672663651416) (21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8020387980456654410613733277656526134211444303826934709265315966533310453777305724365130683122239263995332782626965965691791876523750180543959140777587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74178605249 : Int) * (27755174262637943556680737242377962515349633753141974279332927713639599410286456609349399710945139567588916081214856089340382112001 : Int) * (8020387980456654410613733277656526134211444303826934709265315966533310453777305724365130683122239263995332782626965965691791876523750180543959140777587890625 : Int) = (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249 : Int) * 1173690233025 * 6833479358335784520970226617394259656224461239442999759783500705452937799254040720456246367273666411104480173645062582156347646772861480712890625 := rfl
  have hBridge31 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) = N3.frac (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249) (8020387980456654410613733277656526134211444303826934709265315966533310453777305724365130683122239263995332782626965965691791876523750180543959140777587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1173690233025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (74178605249 : Int) * (74178605249 : Int) * (1377548763098278800650625 : Int) = (5502465476686970352001 : Int) * 1173690233025 * 1173690233025 := rfl
  have hBridge36 : (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) = N3.frac (5502465476686970352001) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G031082E2LogY ^ 2) = (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogY) := pow_two q11EdgeS003G031082E2LogY
  have hBridge38 : (q11EdgeS003G031082E2LogY ^ 2) = N3.frac (5502465476686970352001) (1377548763098278800650625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1377548763098278800650625 - (5502465476686970352001 : Int) * 1) * (1377548763098278800650625 : Int) = (1372046297621591830298624 : Int) * 1 * 1377548763098278800650625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2)) = N3.frac (1372046297621591830298624) (1377548763098278800650625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8020387980456654410613733277656526134211444303826934709265315966533310453777305724365130683122239263995332782626965965691791876523750180543959140777587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377548763098278800650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7988351431802768857537094330568076089226588790031799294526345944970682340327475123890451599530035422430704803579595774633835329628405760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1372046297621591830298624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249 : Int) * 1377548763098278800650625 * (7988351431802768857537094330568076089226588790031799294526345944970682340327475123890451599530035422430704803579595774633835329628405760000000000000000000000 : Int) = (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249 : Int) * 8020387980456654410613733277656526134211444303826934709265315966533310453777305724365130683122239263995332782626965965691791876523750180543959140777587890625 * (1372046297621591830298624 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))) = N3.frac (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249) (7988351431802768857537094330568076089226588790031799294526345944970682340327475123890451599530035422430704803579595774633835329628405760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7988351431802768857537094330568076089226588790031799294526345944970682340327475123890451599530035422430704803579595774633835329628405760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3994175715901384428768547165284038044613294395015899647263172972485341170163737561945225799765017711215352401789797887316917664814202880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249 : Int) * (3994175715901384428768547165284038044613294395015899647263172972485341170163737561945225799765017711215352401789797887316917664814202880000000000000000000000 : Int) = (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249 : Int) * 1 * 7988351431802768857537094330568076089226588790031799294526345944970682340327475123890451599530035422430704803579595774633835329628405760000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2)))) = N3.frac (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249) (3994175715901384428768547165284038044613294395015899647263172972485341170163737561945225799765017711215352401789797887316917664814202880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G031082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G031082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G031082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G031082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1247868838275 : Int) * 549755813888 - (623934419137 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G031082E2LogUp - q11EdgeS003G031082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1247868838274 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (623934419137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1247868838274 : Int) = (1 : Int) * 1099511627776 * (623934419137 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G031082E2LogUp - q11EdgeS003G031082E2LogDown) / q11EdgeS003G031082E2LogDown) = N3.frac (1) (1247868838274) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3994175715901384428768547165284038044613294395015899647263172972485341170163737561945225799765017711215352401789797887316917664814202880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2702055377223095560356407204690395200171446015982302083639155189825023105845413558975098021743013520720318400531600096302672663651416 : Int) * 3994175715901384428768547165284038044613294395015899647263172972485341170163737561945225799765017711215352401789797887316917664814202880000000000000000000000 - (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249 : Int) * 21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625) * (43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000 : Int) = (5561017614431170283699469367350083589801437157407885302268260884406735602121403856616089739247174908830504698265584595720062428669856094717452922188351251637 : Int) * 21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 * 3994175715901384428768547165284038044613294395015899647263172972485341170163737561945225799765017711215352401789797887316917664814202880000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))))) = N3.frac (5561017614431170283699469367350083589801437157407885302268260884406735602121403856616089739247174908830504698265584595720062428669856094717452922188351251637) (43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G031082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5561017614431170283699469367350083589801437157407885302268260884406735602121403856616089739247174908830504698265584595720062428669856094717452922188351251637 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000) * (43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000 : Int) = (-55347118380605835820456548187859832651968329608168252402144993508023882346494983952402719781929797106287550669856648016227033346015234322429086426509436672843 : Int) * 43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))))) + ((q11EdgeS003G031082E2LogK : Rat) * L2.hi)) = N3.frac (-55347118380605835820456548187859832651968329608168252402144993508023882346494983952402719781929797106287550669856648016227033346015234322429086426509436672843) (43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3994175715901384428768547165284038044613294395015899647263172972485341170163737561945225799765017711215352401789797887316917664814202880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2702055377223095560356407204690395200171446015982302083639155189825023105845413558975098021743013520720318400531600096302672663651416 : Int) * 3994175715901384428768547165284038044613294395015899647263172972485341170163737561945225799765017711215352401789797887316917664814202880000000000000000000000 + (2058840115245424664500163464624647715483039585391044823519148503917523957710132254835896123873314212679388760696224834205524081480943084493249 : Int) * 21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625) * (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 : Int) = (1112203522886243115636400953338540518679531779931525185827827897478570604677698008428631872431356259709045982235652708454559549123241723249449100587242020623 : Int) * 21348129408887089212350393961916462124217443602814942821290788017882258004173428434390462918515526746388859545054117624759674072265625 * 3994175715901384428768547165284038044613294395015899647263172972485341170163737561945225799765017711215352401789797887316917664814202880000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))))) = N3.frac (1112203522886243115636400953338540518679531779931525185827827897478570604677698008428631872431356259709045982235652708454559549123241723249449100587242020623) (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1247868838274 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1112203522886243115636400953338540518679531779931525185827827897478570604677698008428631872431356259709045982235652708454559549123241723249449100587242020623 : Int) * 1247868838274 + (1 : Int) * 8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000) * (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 : Int) = (1112203522893284870591302395380679092095914275238343997465599258217710744738590651856975611821147250039618134574388332481035955427124987249449100587242020623 : Int) * 8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 * 1247868838274 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))))) + ((q11EdgeS003G031082E2LogUp - q11EdgeS003G031082E2LogDown) / q11EdgeS003G031082E2LogDown)) = N3.frac (1112203522893284870591302395380679092095914275238343997465599258217710744738590651856975611821147250039618134574388332481035955427124987249449100587242020623) (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G031082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1112203522893284870591302395380679092095914275238343997465599258217710744738590651856975611821147250039618134574388332481035955427124987249449100587242020623 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000) * (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 : Int) = (-11069423676114116350222326742511338064771457470349633776020753124930342886536728948867850791265526707711433945531092111979035648942017985475664331427133071601 : Int) * 8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))))) + ((q11EdgeS003G031082E2LogUp - q11EdgeS003G031082E2LogDown) / q11EdgeS003G031082E2LogDown)) + ((q11EdgeS003G031082E2LogK : Rat) * L2.lo)) = N3.frac (-11069423676114116350222326742511338064771457470349633776020753124930342886536728948867850791265526707711433945531092111979035648942017985475664331427133071601) (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1385080416903 : Int) * 43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000 ≤ (-55347118380605835820456548187859832651968329608168252402144993508023882346494983952402719781929797106287550669856648016227033346015234322429086426509436672843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38916689374542182925629254794588876837078471826084934598287660414564104064202988559798672847091476997669595610407591670952596578186843900022286017603496312832 rfl
  have hInt114 : (-55347118380605835820456548187859832651968329608168252402144993508023882346494983952402719781929797106287550669856648016227033346015234322429086426509436672843 : Int) * 1099511627776 < ((-1385080416903 : Int)+1) * 43935932874915228716454018818124418490746238345174896119894902697338752871801113181397483797415194823368876419687776760486094312956231680000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5019243500373045790824764023535541653667766519089961521607242282774648807598124621598810950323717825699280809280185089533497734769387779977713982396503687167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))))) + ((q11EdgeS003G031082E2LogK : Rat) * L2.hi))) = N3.frac (-1385080416903) 1099511627776 := root129_rdn_cert (-1385080416903 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1385080416901 : Int)-1) * 8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 < (-11069423676114116350222326742511338064771457470349633776020753124930342886536728948867850791265526707711433945531092111979035648942017985475664331427133071601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6748603134156370187447641641128562596539650651667136541336836929185799203350786000476757758462211564499382356454147077651039630043956389570163311021731610623 rfl
  have hInt118 : (-11069423676114116350222326742511338064771457470349633776020753124930342886536728948867850791265526707711433945531092111979035648942017985475664331427133071601 : Int) * 1099511627776 ≤ (-1385080416901 : Int) * 8787186574983045743290803763624883698149247669034979223978980539467750574360222636279496759483038964673775283937555352097218862591246336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2038583440826675555843162122496321101609597017367842682642143610281951371009436635802739001020827400174392927483408274446179232547289946429836688978268389376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))))) + ((q11EdgeS003G031082E2LogUp - q11EdgeS003G031082E2LogDown) / q11EdgeS003G031082E2LogDown)) + ((q11EdgeS003G031082E2LogK : Rat) * L2.lo))) = N3.frac (-1385080416901) 1099511627776 := root129_rup_cert (-1385080416901 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G031082E2LogPositive.lo = N3.frac (-1385080416903) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G031082E2LogPositive.hi = N3.frac (-1385080416901) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1385080416903 : Int) * 1099511627776 = (-1385080416903 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))))) + ((q11EdgeS003G031082E2LogK : Rat) * L2.hi))) = q11EdgeS003G031082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1385080416901 : Int) * 1099511627776 = (-1385080416901 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082E2LogY * q11EdgeS003G031082E2LogP6) / ((1 : Rat) - (q11EdgeS003G031082E2LogY ^ 2))))) + ((q11EdgeS003G031082E2LogUp - q11EdgeS003G031082E2LogDown) / q11EdgeS003G031082E2LogDown)) + ((q11EdgeS003G031082E2LogK : Rat) * L2.lo))) = q11EdgeS003G031082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G031082E2LogValue : QI := ⟨((-1385080416903 : Rat) / 1099511627776), ((-1385080416901 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082E2LogValue_exact : logI q11EdgeS003G031082E2LogArgument = q11EdgeS003G031082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082E2LogArgument q11EdgeS003G031082E2LogK q11EdgeS003G031082E2LogPositive q11EdgeS003G031082E2LogValue q11EdgeS003G031082E2LogK_exact q11EdgeS003G031082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E2LogArgument = N3.frac (477949227167770468850261759631230207773841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (477949227167770468850261759631230207773841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477949227167770468850261759631230207773840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082E2LogPositive.lo = N3.frac (-1385080416903) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G031082E2LogPositive.hi = N3.frac (-1385080416901) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G031082E2LogValue.lo = N3.frac (-1385080416903) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G031082E2LogValue.hi = N3.frac (-1385080416901) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1385080416903 : Int) * 1099511627776 = (-1385080416903 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G031082E2LogPositive.lo = q11EdgeS003G031082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1385080416901 : Int) * 1099511627776 = (-1385080416901 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G031082E2LogPositive.hi = q11EdgeS003G031082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082E2AtanMagnitude : Rat := ((405036980586408487721 : Rat) / 560262680825000000000)
def q11EdgeS003G031082E2AtanReduced : Rat := ((405036980586408487721 : Rat) / 560262680825000000000)
def q11EdgeS003G031082E2AtanRatio : Rat := ((-60640120129366049116 : Rat) / 3456161665059225463163)
def q11EdgeS003G031082E2AtanDown : Rat := ((-9645746301 : Rat) / 549755813888)
def q11EdgeS003G031082E2AtanUp : Rat := ((-19291492601 : Rat) / 1099511627776)
def q11EdgeS003G031082E2AtanIndex : Nat := 3
theorem q11EdgeS003G031082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082E2AtanArgument = q11EdgeS003G031082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082E2AtanArgument = N3.frac (405036980586408487721) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (405036980586408487721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405036980586408487721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082E2AtanMagnitude = N3.frac (405036980586408487721) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (405036980586408487721 : Int) * 560262680825000000000 = (405036980586408487721 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082E2AtanArgument = q11EdgeS003G031082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082E2AtanMagnitude = q11EdgeS003G031082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G031082E2AtanMagnitude = N3.frac (405036980586408487721) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (405036980586408487721 : Int) * 1 ≤ (1 : Int) * 560262680825000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155225700238591512279 rfl
  have hBridge6 : q11EdgeS003G031082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082E2AtanReduced = N3.frac (405036980586408487721) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (405036980586408487721 : Int) * 560262680825000000000 = (405036980586408487721 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082E2AtanMagnitude = q11EdgeS003G031082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082E2AtanIndex_exact : atIdx q11EdgeS003G031082E2AtanReduced = q11EdgeS003G031082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G031082E2AtanReduced = N3.frac (405036980586408487721) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt12 : (1 : Int) * 560262680825000000000 ≤ (405036980586408487721 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2680033163866267901768 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt24 : (3 : Int) * 560262680825000000000 ≤ (405036980586408487721 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1559507802216267901768 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt36 : (5 : Int) * 560262680825000000000 ≤ (405036980586408487721 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438982440566267901768 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G031082E2AtanIndex]
theorem q11EdgeS003G031082E2AtanRatio_exact : (q11EdgeS003G031082E2AtanReduced - (q11EdgeS003G031082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082E2AtanReduced * ((q11EdgeS003G031082E2AtanIndex : Rat) / 4)) = q11EdgeS003G031082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G031082E2AtanReduced = N3.frac (405036980586408487721) (560262680825000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G031082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G031082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G031082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((405036980586408487721 : Int) * 4 - (3 : Int) * 560262680825000000000) * (560262680825000000000 : Int) = (-15160030032341512279 : Int) * 560262680825000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082E2AtanReduced - ((q11EdgeS003G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15160030032341512279) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2241050723300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (405036980586408487721 : Int) * (3 : Int) * (2241050723300000000000 : Int) = (1215110941759225463163 : Int) * 560262680825000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082E2AtanReduced * ((q11EdgeS003G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1215110941759225463163) (2241050723300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2241050723300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2241050723300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2241050723300000000000 + (1215110941759225463163 : Int) * 1) * (2241050723300000000000 : Int) = (3456161665059225463163 : Int) * 1 * 2241050723300000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082E2AtanReduced * ((q11EdgeS003G031082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3456161665059225463163) (2241050723300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2241050723300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3456161665059225463163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3456161665059225463163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-15160030032341512279 : Int) * 2241050723300000000000 * (3456161665059225463163 : Int) = (-60640120129366049116 : Int) * 560262680825000000000 * (3456161665059225463163 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082E2AtanReduced - ((q11EdgeS003G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082E2AtanReduced * ((q11EdgeS003G031082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-60640120129366049116) (3456161665059225463163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082E2AtanRatio = N3.frac (-60640120129366049116) (3456161665059225463163) := rfl
  have hInt35 : (3456161665059225463163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3456161665059225463163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-60640120129366049116 : Int) * 3456161665059225463163 = (-60640120129366049116 : Int) * 3456161665059225463163 := rfl
  have hBridge38 : ((q11EdgeS003G031082E2AtanReduced - ((q11EdgeS003G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082E2AtanReduced * ((q11EdgeS003G031082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082E2AtanDown_exact : rdn q11EdgeS003G031082E2AtanRatio = q11EdgeS003G031082E2AtanDown := by
  have hBridge1 : q11EdgeS003G031082E2AtanRatio = N3.frac (-60640120129366049116) (3456161665059225463163) := rfl
  have hInt2 : 0 < (3456161665059225463163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-19291492602 : Int) * 3456161665059225463163 ≤ (-60640120129366049116 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 834601551975912174110 rfl
  have hInt4 : (-60640120129366049116 : Int) * 1099511627776 < ((-19291492602 : Int)+1) * 3456161665059225463163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2621560113083313289052 rfl
  have hBridge5 : (rdn q11EdgeS003G031082E2AtanRatio) = N3.frac (-19291492602) 1099511627776 := root129_rdn_cert (-19291492602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-19291492602 : Int) * 549755813888 = (-9645746301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082E2AtanRatio) = q11EdgeS003G031082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082E2AtanUp_exact : rup q11EdgeS003G031082E2AtanRatio = q11EdgeS003G031082E2AtanUp := by
  have hBridge1 : q11EdgeS003G031082E2AtanRatio = N3.frac (-60640120129366049116) (3456161665059225463163) := rfl
  have hInt2 : 0 < (3456161665059225463163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-19291492601 : Int)-1) * 3456161665059225463163 < (-60640120129366049116 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 834601551975912174109 rfl
  have hInt4 : (-60640120129366049116 : Int) * 1099511627776 ≤ (-19291492601 : Int) * 3456161665059225463163 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2621560113083313289053 rfl
  have hBridge5 : (rup q11EdgeS003G031082E2AtanRatio) = N3.frac (-19291492601) 1099511627776 := root129_rup_cert (-19291492601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082E2AtanUp = N3.frac (-19291492601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-19291492601 : Int) * 1099511627776 = (-19291492601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082E2AtanRatio) = q11EdgeS003G031082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082E2AtanH0 : Rat := ((970765825742217529927888857391488338617467160875347125504549268860371731111952936764269030108373170079836249731076879333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G031082E2AtanH1 : Rat := ((3211731045033073157096286257915538321172099630475052032640141634131696332083551780512376376506121 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G031082E2AtanH2 : Rat := ((2125270559821875335701915259622259262959579040069010659746605262044329813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G031082E2AtanH3 : Rat := ((1004541856245608551723516572073835294800203606071 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G031082E2AtanH4 : Rat := ((3323708640144900933798575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G031082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082E2AtanP1 : Rat := ((93040421703255182601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G031082E2AtanP2 : Rat := ((8656520070719558013825681897165853125201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G031082E2AtanP3 : Rat := ((805406277862440053563369468799382486767578893566175769827801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G031082E2AtanP4 : Rat := ((74935339734770541676940469383764527614220572375886346026332187631732938581290401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G031082E2AtanP5 : Rat := ((6972015609399745564464615459255512761579180452838631392936312507078338932408543096350519837463513001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G031082E2AtanP6 : Rat := ((648679272420229995096110820872744215510182676827329236343572530872491567980958744603833301202819586748689097193192495601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G031082E2AtanH6_exact : hsum (-q11EdgeS003G031082E2AtanDown ^ 2) 6 0 = q11EdgeS003G031082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge8 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (-93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082E2AtanH5_exact : hsum (-q11EdgeS003G031082E2AtanDown ^ 2) 5 1 = q11EdgeS003G031082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge8 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (-93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-93040421703255182601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH6)) = q11EdgeS003G031082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E2AtanDown ^ 2) 5 0 q11EdgeS003G031082E2AtanH6 q11EdgeS003G031082E2AtanH5 q11EdgeS003G031082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e590685994264645 : q11EdgeS003G031082E2AtanH4 = N3.frac (3323708640144900933798575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanH4_exact : hsum (-q11EdgeS003G031082E2AtanDown ^ 2) 4 2 = q11EdgeS003G031082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge8 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (-93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E2AtanH4 = N3.frac (3323708640144900933798575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e590685994264645
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-93040421703255182601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-93040421703255182601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH5) = N3.frac (-93040421703255182601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-93040421703255182601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323708640144900933798575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH5)) = N3.frac (3323708640144900933798575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323708640144900933798575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323708640144900933798575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH5)) = q11EdgeS003G031082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E2AtanDown ^ 2) 4 1 q11EdgeS003G031082E2AtanH5 q11EdgeS003G031082E2AtanH4 q11EdgeS003G031082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f59ee4944a22e16 : q11EdgeS003G031082E2AtanH3 = N3.frac (1004541856245608551723516572073835294800203606071) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanH3_exact : hsum (-q11EdgeS003G031082E2AtanDown ^ 2) 3 3 = q11EdgeS003G031082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge8 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (-93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E2AtanH3 = N3.frac (1004541856245608551723516572073835294800203606071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9f59ee4944a22e16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E2AtanH4 = N3.frac (3323708640144900933798575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e590685994264645
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-93040421703255182601 : Int) * (3323708640144900933798575 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-34359917055314934502392916944183030464288175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH4) = N3.frac (-34359917055314934502392916944183030464288175) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-34359917055314934502392916944183030464288175 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004541856245608551723516572073835294800203606071 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH4)) = N3.frac (1004541856245608551723516572073835294800203606071) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004541856245608551723516572073835294800203606071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004541856245608551723516572073835294800203606071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH4)) = q11EdgeS003G031082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E2AtanDown ^ 2) 3 2 q11EdgeS003G031082E2AtanH4 q11EdgeS003G031082E2AtanH3 q11EdgeS003G031082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_941f61417895d88d : q11EdgeS003G031082E2AtanH2 = N3.frac (2125270559821875335701915259622259262959579040069010659746605262044329813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanH2_exact : hsum (-q11EdgeS003G031082E2AtanDown ^ 2) 2 4 = q11EdgeS003G031082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge8 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (-93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E2AtanH2 = N3.frac (2125270559821875335701915259622259262959579040069010659746605262044329813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_941f61417895d88d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E2AtanH3 = N3.frac (1004541856245608551723516572073835294800203606071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9f59ee4944a22e16
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-93040421703255182601 : Int) * (1004541856245608551723516572073835294800203606071 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-93462997923662165597909191812915279072504671893679848690439777170671 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH3) = N3.frac (-93462997923662165597909191812915279072504671893679848690439777170671) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-93462997923662165597909191812915279072504671893679848690439777170671 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125270559821875335701915259622259262959579040069010659746605262044329813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH3)) = N3.frac (2125270559821875335701915259622259262959579040069010659746605262044329813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125270559821875335701915259622259262959579040069010659746605262044329813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125270559821875335701915259622259262959579040069010659746605262044329813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH3)) = q11EdgeS003G031082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E2AtanDown ^ 2) 2 3 q11EdgeS003G031082E2AtanH3 q11EdgeS003G031082E2AtanH2 q11EdgeS003G031082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33cf645da83653c1 : q11EdgeS003G031082E2AtanH1 = N3.frac (3211731045033073157096286257915538321172099630475052032640141634131696332083551780512376376506121) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanH1_exact : hsum (-q11EdgeS003G031082E2AtanDown ^ 2) 1 5 = q11EdgeS003G031082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge8 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (-93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E2AtanH1 = N3.frac (3211731045033073157096286257915538321172099630475052032640141634131696332083551780512376376506121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33cf645da83653c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E2AtanH2 = N3.frac (2125270559821875335701915259622259262959579040069010659746605262044329813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_941f61417895d88d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-93040421703255182601 : Int) * (2125270559821875335701915259622259262959579040069010659746605262044329813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-197736069119340501867284959504887893207989200127599054342136294062934130413223890197983183613 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH2) = N3.frac (-197736069119340501867284959504887893207989200127599054342136294062934130413223890197983183613) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-197736069119340501867284959504887893207989200127599054342136294062934130413223890197983183613 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211731045033073157096286257915538321172099630475052032640141634131696332083551780512376376506121 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH2)) = N3.frac (3211731045033073157096286257915538321172099630475052032640141634131696332083551780512376376506121) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211731045033073157096286257915538321172099630475052032640141634131696332083551780512376376506121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211731045033073157096286257915538321172099630475052032640141634131696332083551780512376376506121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH2)) = q11EdgeS003G031082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E2AtanDown ^ 2) 1 4 q11EdgeS003G031082E2AtanH2 q11EdgeS003G031082E2AtanH1 q11EdgeS003G031082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fd7ab47d4dab44e6 : q11EdgeS003G031082E2AtanH0 = N3.frac (970765825742217529927888857391488338617467160875347125504549268860371731111952936764269030108373170079836249731076879333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanH0_exact : hsum (-q11EdgeS003G031082E2AtanDown ^ 2) 0 6 = q11EdgeS003G031082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge8 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (-93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E2AtanH0 = N3.frac (970765825742217529927888857391488338617467160875347125504549268860371731111952936764269030108373170079836249731076879333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd7ab47d4dab44e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E2AtanH1 = N3.frac (3211731045033073157096286257915538321172099630475052032640141634131696332083551780512376376506121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33cf645da83653c1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-93040421703255182601 : Int) * (3211731045033073157096286257915538321172099630475052032640141634131696332083551780512376376506121 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-99606936942437862666690676050305539697614748921480393696680620242853337738332700978490411991151309639063950083066907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH1) = N3.frac (-99606936942437862666690676050305539697614748921480393696680620242853337738332700978490411991151309639063950083066907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-99606936942437862666690676050305539697614748921480393696680620242853337738332700978490411991151309639063950083066907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970765825742217529927888857391488338617467160875347125504549268860371731111952936764269030108373170079836249731076879333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH1)) = N3.frac (970765825742217529927888857391488338617467160875347125504549268860371731111952936764269030108373170079836249731076879333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970765825742217529927888857391488338617467160875347125504549268860371731111952936764269030108373170079836249731076879333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970765825742217529927888857391488338617467160875347125504549268860371731111952936764269030108373170079836249731076879333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082E2AtanDown ^ 2)) * q11EdgeS003G031082E2AtanH1)) = q11EdgeS003G031082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E2AtanDown ^ 2) 0 5 q11EdgeS003G031082E2AtanH1 q11EdgeS003G031082E2AtanH0 q11EdgeS003G031082E2AtanH1_exact hBridge33
theorem q11EdgeS003G031082E2AtanP0_exact : (q11EdgeS003G031082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d03dc11667886e04 : q11EdgeS003G031082E2AtanP1 = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanP1_exact : (q11EdgeS003G031082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G031082E2AtanP1 = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d03dc11667886e04
  have hBridge2 : q11EdgeS003G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge10 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (93040421703255182601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E2AtanP0 * (q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93040421703255182601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (93040421703255182601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E2AtanP0 * (q11EdgeS003G031082E2AtanDown ^ 2)) = q11EdgeS003G031082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2AtanDown ^ 2) 0 q11EdgeS003G031082E2AtanP0 q11EdgeS003G031082E2AtanP1 q11EdgeS003G031082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63eac29dd32de212 : q11EdgeS003G031082E2AtanP2 = N3.frac (8656520070719558013825681897165853125201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanP2_exact : (q11EdgeS003G031082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G031082E2AtanP2 = N3.frac (8656520070719558013825681897165853125201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63eac29dd32de212
  have hBridge2 : q11EdgeS003G031082E2AtanP1 = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d03dc11667886e04
  have hBridge3 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge10 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93040421703255182601 : Int) * (93040421703255182601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8656520070719558013825681897165853125201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E2AtanP1 * (q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (8656520070719558013825681897165853125201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8656520070719558013825681897165853125201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8656520070719558013825681897165853125201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E2AtanP1 * (q11EdgeS003G031082E2AtanDown ^ 2)) = q11EdgeS003G031082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2AtanDown ^ 2) 1 q11EdgeS003G031082E2AtanP1 q11EdgeS003G031082E2AtanP2 q11EdgeS003G031082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_05cfe5003496bfae : q11EdgeS003G031082E2AtanP3 = N3.frac (805406277862440053563369468799382486767578893566175769827801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanP3_exact : (q11EdgeS003G031082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G031082E2AtanP3 = N3.frac (805406277862440053563369468799382486767578893566175769827801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_05cfe5003496bfae
  have hBridge2 : q11EdgeS003G031082E2AtanP2 = N3.frac (8656520070719558013825681897165853125201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63eac29dd32de212
  have hBridge3 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge10 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8656520070719558013825681897165853125201 : Int) * (93040421703255182601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (805406277862440053563369468799382486767578893566175769827801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E2AtanP2 * (q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (805406277862440053563369468799382486767578893566175769827801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805406277862440053563369468799382486767578893566175769827801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (805406277862440053563369468799382486767578893566175769827801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E2AtanP2 * (q11EdgeS003G031082E2AtanDown ^ 2)) = q11EdgeS003G031082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2AtanDown ^ 2) 2 q11EdgeS003G031082E2AtanP2 q11EdgeS003G031082E2AtanP3 q11EdgeS003G031082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ca33ddcc935fa1ae : q11EdgeS003G031082E2AtanP4 = N3.frac (74935339734770541676940469383764527614220572375886346026332187631732938581290401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanP4_exact : (q11EdgeS003G031082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G031082E2AtanP4 = N3.frac (74935339734770541676940469383764527614220572375886346026332187631732938581290401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ca33ddcc935fa1ae
  have hBridge2 : q11EdgeS003G031082E2AtanP3 = N3.frac (805406277862440053563369468799382486767578893566175769827801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_05cfe5003496bfae
  have hBridge3 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge10 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (805406277862440053563369468799382486767578893566175769827801 : Int) * (93040421703255182601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (74935339734770541676940469383764527614220572375886346026332187631732938581290401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E2AtanP3 * (q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (74935339734770541676940469383764527614220572375886346026332187631732938581290401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74935339734770541676940469383764527614220572375886346026332187631732938581290401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (74935339734770541676940469383764527614220572375886346026332187631732938581290401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E2AtanP3 * (q11EdgeS003G031082E2AtanDown ^ 2)) = q11EdgeS003G031082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2AtanDown ^ 2) 3 q11EdgeS003G031082E2AtanP3 q11EdgeS003G031082E2AtanP4 q11EdgeS003G031082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95aaa2cf3902fe5d : q11EdgeS003G031082E2AtanP5 = N3.frac (6972015609399745564464615459255512761579180452838631392936312507078338932408543096350519837463513001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanP5_exact : (q11EdgeS003G031082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G031082E2AtanP5 = N3.frac (6972015609399745564464615459255512761579180452838631392936312507078338932408543096350519837463513001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_95aaa2cf3902fe5d
  have hBridge2 : q11EdgeS003G031082E2AtanP4 = N3.frac (74935339734770541676940469383764527614220572375886346026332187631732938581290401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ca33ddcc935fa1ae
  have hBridge3 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge10 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74935339734770541676940469383764527614220572375886346026332187631732938581290401 : Int) * (93040421703255182601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6972015609399745564464615459255512761579180452838631392936312507078338932408543096350519837463513001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E2AtanP4 * (q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (6972015609399745564464615459255512761579180452838631392936312507078338932408543096350519837463513001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6972015609399745564464615459255512761579180452838631392936312507078338932408543096350519837463513001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6972015609399745564464615459255512761579180452838631392936312507078338932408543096350519837463513001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E2AtanP4 * (q11EdgeS003G031082E2AtanDown ^ 2)) = q11EdgeS003G031082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2AtanDown ^ 2) 4 q11EdgeS003G031082E2AtanP4 q11EdgeS003G031082E2AtanP5 q11EdgeS003G031082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_babaa4370a261ebc : q11EdgeS003G031082E2AtanP6 = N3.frac (648679272420229995096110820872744215510182676827329236343572530872491567980958744603833301202819586748689097193192495601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanP6_exact : (q11EdgeS003G031082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G031082E2AtanP6 = N3.frac (648679272420229995096110820872744215510182676827329236343572530872491567980958744603833301202819586748689097193192495601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_babaa4370a261ebc
  have hBridge2 : q11EdgeS003G031082E2AtanP5 = N3.frac (6972015609399745564464615459255512761579180452838631392936312507078338932408543096350519837463513001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_95aaa2cf3902fe5d
  have hBridge3 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9645746301 : Int) * (-9645746301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (93040421703255182601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E2AtanDown ^ 2) = (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanDown) := pow_two q11EdgeS003G031082E2AtanDown
  have hBridge10 : (q11EdgeS003G031082E2AtanDown ^ 2) = N3.frac (93040421703255182601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6972015609399745564464615459255512761579180452838631392936312507078338932408543096350519837463513001 : Int) * (93040421703255182601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (648679272420229995096110820872744215510182676827329236343572530872491567980958744603833301202819586748689097193192495601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E2AtanP5 * (q11EdgeS003G031082E2AtanDown ^ 2)) = N3.frac (648679272420229995096110820872744215510182676827329236343572530872491567980958744603833301202819586748689097193192495601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (648679272420229995096110820872744215510182676827329236343572530872491567980958744603833301202819586748689097193192495601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (648679272420229995096110820872744215510182676827329236343572530872491567980958744603833301202819586748689097193192495601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E2AtanP5 * (q11EdgeS003G031082E2AtanDown ^ 2)) = q11EdgeS003G031082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E2AtanDown ^ 2) 5 q11EdgeS003G031082E2AtanP5 q11EdgeS003G031082E2AtanP6 q11EdgeS003G031082E2AtanP5_exact hBridge19
def q11EdgeS003G031082E2AtanSeries : QI := ⟨((-36790299935393206792348567485999918905901205016056212024746114393796208628818071006918494307940519381105598090977944570141016593688628283219957735285167661 : Rat) / (5005 * 2 ^ 507)), ((-36790299933485937322820856396427926123857893458414428510073864276431166704574414825912389291203915265260645699155902418969514986110656547362994101374839251 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G031082E2AtanShifted : QI := ⟨((125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603 : Rat) / (477313995361328125 * 2 ^ 507)), ((125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G031082E2AtanPositive : QI := ⟨((125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603 : Rat) / (477313995361328125 * 2 ^ 507)), ((125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G031082E2AtanValue : QI := ⟨((688247438233 : Rat) / 1099511627776), ((688247438235 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_89584fd6fb3d050b : q11EdgeS003G031082E2AtanSeries.lo = N3.frac (-36790299935393206792348567485999918905901205016056212024746114393796208628818071006918494307940519381105598090977944570141016593688628283219957735285167661) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83251f9933e99053 : q11EdgeS003G031082E2AtanSeries.hi = N3.frac (-36790299933485937322820856396427926123857893458414428510073864276431166704574414825912389291203915265260645699155902418969514986110656547362994101374839251) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanSeries_exact : atser q11EdgeS003G031082E2AtanRatio = q11EdgeS003G031082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082E2AtanRatio q11EdgeS003G031082E2AtanDown q11EdgeS003G031082E2AtanUp q11EdgeS003G031082E2AtanH0 q11EdgeS003G031082E2AtanP6 q11EdgeS003G031082E2AtanSeries
    q11EdgeS003G031082E2AtanDown_exact q11EdgeS003G031082E2AtanUp_exact q11EdgeS003G031082E2AtanH0_exact q11EdgeS003G031082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E2AtanDown = N3.frac (-9645746301) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082E2AtanUp = N3.frac (-19291492601) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082E2AtanH0 = N3.frac (970765825742217529927888857391488338617467160875347125504549268860371731111952936764269030108373170079836249731076879333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd7ab47d4dab44e6
  have hBridge7 : q11EdgeS003G031082E2AtanP6 = N3.frac (648679272420229995096110820872744215510182676827329236343572530872491567980958744603833301202819586748689097193192495601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_babaa4370a261ebc
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9645746301 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9645746300 rfl
  have hBridge11 : q11EdgeS003G031082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-9645746301 : Int) * (970765825742217529927888857391488338617467160875347125504549268860371731111952936764269030108373170079836249731076879333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-9363760872790205318839290742923065151104069321002351457926488868782185110858086656680034906136698134425224380529247053572908097233 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanH0) = N3.frac (-9363760872790205318839290742923065151104069321002351457926488868782185110858086656680034906136698134425224380529247053572908097233) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G031082E2AtanDown) = N3.frac (9645746301) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9645746301) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9645746301 : Int) * (648679272420229995096110820872744215510182676827329236343572530872491567980958744603833301202819586748689097193192495601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6256995692482804792767559089919346108476491382841489397170169504788543844506022849196028775497715879651516475850265996824304521901 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G031082E2AtanDown) * q11EdgeS003G031082E2AtanP6) = N3.frac (6256995692482804792767559089919346108476491382841489397170169504788543844506022849196028775497715879651516475850265996824304521901) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6256995692482804792767559089919346108476491382841489397170169504788543844506022849196028775497715879651516475850265996824304521901 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6256995692482804792767559089919346108476491382841489397170169504788543844506022849196028775497715879651516475850265996824304521901 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G031082E2AtanDown) * q11EdgeS003G031082E2AtanP6) / (13 : Rat)) = N3.frac (6256995692482804792767559089919346108476491382841489397170169504788543844506022849196028775497715879651516475850265996824304521901) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-9363760872790205318839290742923065151104069321002351457926488868782185110858086656680034906136698134425224380529247053572908097233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6256995692482804792767559089919346108476491382841489397170169504788543844506022849196028775497715879651516475850265996824304521901 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-36790299935393206792348567485999918905901205016056212024746114393796208628818071006918494307940519381105598090977944570141016593688628283219957735285167661 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanH0) - (((-q11EdgeS003G031082E2AtanDown) * q11EdgeS003G031082E2AtanP6) / (13 : Rat))) = N3.frac (-36790299935393206792348567485999918905901205016056212024746114393796208628818071006918494307940519381105598090977944570141016593688628283219957735285167661) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-9363760872790205318839290742923065151104069321002351457926488868782185110858086656680034906136698134425224380529247053572908097233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6256995692482804792767559089919346108476491382841489397170169504788543844506022849196028775497715879651516475850265996824304521901 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-36790299935393206792343749599316707146210773995556974128242587495431420681982249976399807129180249743511717148820811328913684926002223578402403020803303891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanH0) + (((-q11EdgeS003G031082E2AtanDown) * q11EdgeS003G031082E2AtanP6) / (13 : Rat))) = N3.frac (-36790299935393206792343749599316707146210773995556974128242587495431420681982249976399807129180249743511717148820811328913684926002223578402403020803303891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-19291492601 : Int) * 549755813888 - (-9645746301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G031082E2AtanUp - q11EdgeS003G031082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-36790299935393206792343749599316707146210773995556974128242587495431420681982249976399807129180249743511717148820811328913684926002223578402403020803303891 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-36790299933485937322820856396427926123857893458414428510073864276431166704574414825912389291203915265260645699155902418969514986110656547362994101374839251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanH0) + (((-q11EdgeS003G031082E2AtanDown) * q11EdgeS003G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G031082E2AtanUp - q11EdgeS003G031082E2AtanDown)) = N3.frac (-36790299933485937322820856396427926123857893458414428510073864276431166704574414825912389291203915265260645699155902418969514986110656547362994101374839251) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G031082E2AtanSeries.lo = N3.frac (-36790299935393206792348567485999918905901205016056212024746114393796208628818071006918494307940519381105598090977944570141016593688628283219957735285167661) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89584fd6fb3d050b
  have hBridge53 : q11EdgeS003G031082E2AtanSeries.hi = N3.frac (-36790299933485937322820856396427926123857893458414428510073864276431166704574414825912389291203915265260645699155902418969514986110656547362994101374839251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83251f9933e99053
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-36790299935393206792348567485999918905901205016056212024746114393796208628818071006918494307940519381105598090977944570141016593688628283219957735285167661 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-36790299935393206792348567485999918905901205016056212024746114393796208628818071006918494307940519381105598090977944570141016593688628283219957735285167661 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanH0) - (((-q11EdgeS003G031082E2AtanDown) * q11EdgeS003G031082E2AtanP6) / (13 : Rat))) = q11EdgeS003G031082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-36790299933485937322820856396427926123857893458414428510073864276431166704574414825912389291203915265260645699155902418969514986110656547362994101374839251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-36790299933485937322820856396427926123857893458414428510073864276431166704574414825912389291203915265260645699155902418969514986110656547362994101374839251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G031082E2AtanDown * q11EdgeS003G031082E2AtanH0) + (((-q11EdgeS003G031082E2AtanDown) * q11EdgeS003G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G031082E2AtanUp - q11EdgeS003G031082E2AtanDown)) = q11EdgeS003G031082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e9a5aed7c8db6324 : q11EdgeS003G031082E2AtanShifted.lo = N3.frac (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0a0115da1cf91fe : q11EdgeS003G031082E2AtanShifted.hi = N3.frac (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanShifted_exact : atanS q11EdgeS003G031082E2AtanReduced = q11EdgeS003G031082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082E2AtanReduced q11EdgeS003G031082E2AtanRatio q11EdgeS003G031082E2AtanIndex q11EdgeS003G031082E2AtanSeries q11EdgeS003G031082E2AtanShifted
    q11EdgeS003G031082E2AtanIndex_exact q11EdgeS003G031082E2AtanRatio_exact q11EdgeS003G031082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082E2AtanSeries.lo = N3.frac (-36790299935393206792348567485999918905901205016056212024746114393796208628818071006918494307940519381105598090977944570141016593688628283219957735285167661) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89584fd6fb3d050b
  have hBridge9 : q11EdgeS003G031082E2AtanSeries.hi = N3.frac (-36790299933485937322820856396427926123857893458414428510073864276431166704574414825912389291203915265260645699155902418969514986110656547362994101374839251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83251f9933e99053
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-36790299935393206792348567485999918905901205016056212024746114393796208628818071006918494307940519381105598090977944570141016593688628283219957735285167661 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G031082E2AtanSeries.lo) = N3.frac (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-36790299933485937322820856396427926123857893458414428510073864276431166704574414825912389291203915265260645699155902418969514986110656547362994101374839251 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G031082E2AtanSeries.hi) = N3.frac (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082E2AtanShifted.lo = N3.frac (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9a5aed7c8db6324
  have hBridge21 : q11EdgeS003G031082E2AtanShifted.hi = N3.frac (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0a0115da1cf91fe
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G031082E2AtanSeries.lo) = q11EdgeS003G031082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G031082E2AtanSeries.hi) = q11EdgeS003G031082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5a5a904525515153 : q11EdgeS003G031082E2AtanPositive.lo = N3.frac (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d194517cdfb7d96 : q11EdgeS003G031082E2AtanPositive.hi = N3.frac (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E2AtanPositive_exact : atanP q11EdgeS003G031082E2AtanMagnitude = q11EdgeS003G031082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082E2AtanMagnitude q11EdgeS003G031082E2AtanReduced q11EdgeS003G031082E2AtanShifted q11EdgeS003G031082E2AtanPositive
    q11EdgeS003G031082E2AtanReduced_exact q11EdgeS003G031082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E2AtanMagnitude = N3.frac (405036980586408487721) (560262680825000000000) := rfl
  have hInt5 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (405036980586408487721 : Int) * 1 ≤ (1 : Int) * 560262680825000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155225700238591512279 rfl
  have hBridge8 : q11EdgeS003G031082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082E2AtanShifted.lo = N3.frac (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9a5aed7c8db6324
  have hBridge10 : q11EdgeS003G031082E2AtanShifted.hi = N3.frac (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0a0115da1cf91fe
  have hBridge11 : q11EdgeS003G031082E2AtanPositive.lo = N3.frac (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a5a904525515153
  have hBridge12 : q11EdgeS003G031082E2AtanPositive.hi = N3.frac (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d194517cdfb7d96
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G031082E2AtanShifted.lo = q11EdgeS003G031082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G031082E2AtanShifted.hi = q11EdgeS003G031082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G031082E2AtanValue_exact : atanI q11EdgeS003G031082E2AtanArgument = q11EdgeS003G031082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082E2AtanArgument q11EdgeS003G031082E2AtanMagnitude q11EdgeS003G031082E2AtanPositive q11EdgeS003G031082E2AtanValue
    q11EdgeS003G031082E2AtanMagnitude_exact q11EdgeS003G031082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E2AtanArgument = N3.frac (405036980586408487721) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (405036980586408487721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405036980586408487721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082E2AtanPositive.lo = N3.frac (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a5a904525515153
  have hBridge10 : q11EdgeS003G031082E2AtanPositive.hi = N3.frac (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d194517cdfb7d96
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (688247438233 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95336706968974303824996262644408056845813879967997424283154235560713635374413827408940310310816228931827554520164950042117871986761979974508275156661632196069056397180928 rfl
  have hInt13 : (125186283723836261493980641293216418540070600225670743052168294016801030996388849915992807368003155481374067087201285519684015514612089490919218326419901888953221379957603 : Int) * 1099511627776 < ((688247438233 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104654992158469422486234382285061349365664311443691287525486795900726179701335637278446979875843320708555597995196843847056107127155944735353898678602367803930943602819071 rfl
  have hBridge14 : (rdn q11EdgeS003G031082E2AtanPositive.lo) = N3.frac (688247438233) 1099511627776 := root129_rdn_cert (688247438233 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((688247438235 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95336707189372694508973498447623643017089955159980197915320183048568876188761439375106878523370189621831081380516758566203736807284296723368677140418003470290053907873791 rfl
  have hInt17 : (125186283724018152884936068086182744024312902300581614237046483072982182477156885038202662654798322910600500893026491264466334168948775798802319654043639646464902401449117 : Int) * 1099511627776 ≤ (688247438235 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104654991938071031802257146481845763194388236251708513893320848412870938886988025312280411663289360018552071134845035322970242306633627986493496694845996529709946092126208 rfl
  have hBridge18 : (rup q11EdgeS003G031082E2AtanPositive.hi) = N3.frac (688247438235) 1099511627776 := root129_rup_cert (688247438235 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082E2AtanValue.lo = N3.frac (688247438233) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082E2AtanValue.hi = N3.frac (688247438235) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (688247438233 : Int) * 1099511627776 = (688247438233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082E2AtanPositive.lo) = q11EdgeS003G031082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (688247438235 : Int) * 1099511627776 = (688247438235 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082E2AtanPositive.hi) = q11EdgeS003G031082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082E2 : EV := ⟨⟨((-131077801795 : Rat) / 549755813888), ((-65538900897 : Rat) / 274877906944)⟩, ⟨((-1385080416903 : Rat) / 2199023255552), ((-1385080416901 : Rat) / 2199023255552)⟩, ⟨((688247438233 : Rat) / 1099511627776), ((688247438235 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G031082E2AtU_exact : edge q11EdgeS003G031082E2U q11EdgeS003G031082Y = q11EdgeS003G031082E2 := by
  refine q11Edge082_exact q11EdgeS003G031082E2U q11EdgeS003G031082Y q11EdgeS003G031082E2LogArgument q11EdgeS003G031082E2AtanArgument q11EdgeS003G031082E2LogValue q11EdgeS003G031082E2AtanValue q11EdgeS003G031082E2
    q11EdgeS003G031082E2LogArgument_exact q11EdgeS003G031082E2AtanArgument_exact q11EdgeS003G031082E2LogValue_exact q11EdgeS003G031082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E2U = N3.frac (405036980586408487721) (1297885322022877645000) := rfl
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
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (405036980586408487721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405036980586408487721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082E2LogValue.lo = N3.frac (-1385080416903) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G031082E2LogValue.hi = N3.frac (-1385080416901) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1385080416903 : Int) * (2199023255552 : Int) = (-1385080416903 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.lo) = N3.frac (-1385080416903) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1385080416901 : Int) * (2199023255552 : Int) = (-1385080416901 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.hi) = N3.frac (-1385080416901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082E2AtanValue.lo = N3.frac (688247438233) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082E2AtanValue.hi = N3.frac (688247438235) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1385080416903 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3584103672455 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3584103672455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (570816001233580856226252587008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (405036980586408487721 : Int) * (-3584103672455 : Int) * (570816001233580856226252587008000 : Int) = (-290338905919966240059923774685011 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.lo) - (1 : Rat))) = N3.frac (-290338905919966240059923774685011) (570816001233580856226252587008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (688247438233 : Int) * (4459500009637350439267598336 : Int) = (1204997983797997440569453125 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082E2AtanValue.lo) = N3.frac (1204997983797997440569453125) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (570816001233580856226252587008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (570816001233580856226252587008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-290338905919966240059923774685011 : Int) * 4459500009637350439267598336 + (1204997983797997440569453125 : Int) * 570816001233580856226252587008000) * (570816001233580856226252587008000 : Int) = (-136099163993822567667033774685011 : Int) * 570816001233580856226252587008000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E2AtanValue.lo)) = N3.frac (-136099163993822567667033774685011) (570816001233580856226252587008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1385080416901 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3584103672453 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3584103672453) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (405036980586408487721 : Int) * (-3584103672453 : Int) * (2854080006167904281131262935040000 : Int) = (-1451694529599021126338446056449613 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1451694529599021126338446056449613) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (688247438235 : Int) * (4459500009637350439267598336 : Int) = (1204997983801499082324609375 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082E2AtanValue.hi) = N3.frac (1204997983801499082324609375) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1451694529599021126338446056449613 : Int) * 4459500009637350439267598336 + (1204997983801499082324609375 : Int) * 2854080006167904281131262935040000) * (2854080006167904281131262935040000 : Int) = (-680495819966061713650696056449613 : Int) * 2854080006167904281131262935040000 * 4459500009637350439267598336 := rfl
  have hBridge77 : ((q11EdgeS003G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E2AtanValue.hi)) = N3.frac (-680495819966061713650696056449613) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (570816001233580856226252587008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-262155603590 : Int) * 570816001233580856226252587008000 ≤ (-136099163993822567667033774685011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 418953356958044173395165880254464 rfl
  have hInt80 : (-136099163993822567667033774685011 : Int) * 1099511627776 < ((-262155603590 : Int)+1) * 570816001233580856226252587008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151862644275536682831086706753535 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E2AtanValue.lo))) = N3.frac (-262155603590) 1099511627776 := root129_rdn_cert (-262155603590 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2854080006167904281131262935040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-262155603588 : Int)-1) * 2854080006167904281131262935040000 < (-680495819966061713650696056449613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2595433846994557970936924903309311 rfl
  have hInt84 : (-680495819966061713650696056449613 : Int) * 1099511627776 ≤ (-262155603588 : Int) * 2854080006167904281131262935040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258646159173346310194338031730688 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E2AtanValue.hi))) = N3.frac (-262155603588) 1099511627776 := root129_rup_cert (-262155603588 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082E2.g.lo = N3.frac (-131077801795) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-262155603590 : Int) * 549755813888 = (-131077801795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E2AtanValue.lo))) = q11EdgeS003G031082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082E2.g.hi = N3.frac (-65538900897) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-262155603588 : Int) * 274877906944 = (-65538900897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E2AtanValue.hi))) = q11EdgeS003G031082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082E2.l.lo = N3.frac (-1385080416903) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1385080416903 : Int) * 2199023255552 = (-1385080416903 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.lo) = q11EdgeS003G031082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082E2.l.hi = N3.frac (-1385080416901) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1385080416901 : Int) * 2199023255552 = (-1385080416901 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E2LogValue.hi) = q11EdgeS003G031082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082E2.a.lo = N3.frac (688247438233) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (688247438233 : Int) * 1099511627776 = (688247438233 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082E2AtanValue.lo = q11EdgeS003G031082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082E2.a.hi = N3.frac (688247438235) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (688247438235 : Int) * 1099511627776 = (688247438235 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G031082E2AtanValue.hi = q11EdgeS003G031082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082E2_exact : edge (q11EdgeS003G031082X - 2) q11EdgeS003G031082Y = q11EdgeS003G031082E2 := by
  rw [q11EdgeS003G031082E2U_exact]
  exact q11EdgeS003G031082E2AtU_exact

end Li2Lean.P0.Q11Data
end
