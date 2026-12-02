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
def q11EdgeS003G031082P08U : Rat := ((1378450972103566721471 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082P08LogArgument : Rat := ((2214021354018483902448457505420251692403841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082P08AtanArgument : Rat := ((1378450972103566721471 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082P08U_exact : q11EdgeS003G031082X - pinnedEdge 8 = q11EdgeS003G031082P08U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 32 - (40 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (1378450972103566721471 : Int) * 1297885322022877645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G031082X - pinnedEdge 8) = N3.frac (1378450972103566721471) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082P08U = N3.frac (1378450972103566721471) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1378450972103566721471 : Int) * 1297885322022877645000 = (1378450972103566721471 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X - pinnedEdge 8) = q11EdgeS003G031082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082P08LogArgument_exact : q11EdgeS003G031082P08U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082P08LogArgument := by
  have hBridge1 : q11EdgeS003G031082P08U = N3.frac (1378450972103566721471) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1378450972103566721471 : Int) * (1378450972103566721471 : Int) * (1684506309122428803295376766640746025000000 : Int) = (1900127082493268079767832505420251692403841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082P08U * q11EdgeS003G031082P08U) = N3.frac (1900127082493268079767832505420251692403841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08U ^ 2) = (q11EdgeS003G031082P08U * q11EdgeS003G031082P08U) := pow_two q11EdgeS003G031082P08U
  have hBridge8 : (q11EdgeS003G031082P08U ^ 2) = N3.frac (1900127082493268079767832505420251692403841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1900127082493268079767832505420251692403841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (2214021354018483902448457505420251692403841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082P08U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (2214021354018483902448457505420251692403841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082P08LogArgument = N3.frac (2214021354018483902448457505420251692403841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2214021354018483902448457505420251692403841 : Int) * 1684506309122428803295376766640746025000000 = (2214021354018483902448457505420251692403841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082P08U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082P08AtanArgument_exact : q11EdgeS003G031082P08U / q11EdgeS003G031082Y = q11EdgeS003G031082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G031082P08U = N3.frac (1378450972103566721471) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1378450972103566721471 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (1378450972103566721471 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082P08U / q11EdgeS003G031082Y) = N3.frac (1378450972103566721471) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082P08AtanArgument = N3.frac (1378450972103566721471) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1378450972103566721471 : Int) * 560262680825000000000 = (1378450972103566721471 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082P08U / q11EdgeS003G031082Y) = q11EdgeS003G031082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082P08LogK : Int := 0
def q11EdgeS003G031082P08LogDown : Rat := ((180642112299 : Rat) / 137438953472)
def q11EdgeS003G031082P08LogUp : Rat := ((1445136898393 : Rat) / 1099511627776)
def q11EdgeS003G031082P08LogY : Rat := ((43203158827 : Rat) / 318081065771)
theorem q11EdgeS003G031082P08LogK_exact : logRed q11EdgeS003G031082P08LogArgument = q11EdgeS003G031082P08LogK := by
  have hBridge1 : q11EdgeS003G031082P08LogArgument = N3.frac (2214021354018483902448457505420251692403841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-518598386832419436255971216923475235802239 : Int) * 2214021354018483902448457505420251692403841 + (681616860909640699220664876717568103929600 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082P08LogArgument.num = (2214021354018483902448457505420251692403841 : Int) ∧ q11EdgeS003G031082P08LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (-518598386832419436255971216923475235802239) (681616860909640699220664876717568103929600) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2214021354018483902448457505420251692403841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2214021354018483902448457505420251692403841 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2214021354018483902448457505420251692403841 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1684506309122428803295376766640746025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1684506309122428803295376766640746025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1684506309122428803295376766640746025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2214021354018483902448457505420251692403841 : Int) * 1 * (1684506309122428803295376766640746025000000 : Int) = (2214021354018483902448457505420251692403841 : Int) * 1684506309122428803295376766640746025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082P08LogArgument / pow2z (0 : Int)) = N3.frac (2214021354018483902448457505420251692403841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2214021354018483902448457505420251692403841 : Int) * 3 ≤ (4 : Int) * 1684506309122428803295376766640746025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95961174434263505836134550302229022788477 rfl
  have hBridge42 : (q11EdgeS003G031082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt45 : (2 : Int) * 1684506309122428803295376766640746025000000 ≤ (2214021354018483902448457505420251692403841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3273051443810594100754618982979263027211523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G031082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2214021354018483902448457505420251692403841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G031082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G031082P08LogDown_exact : rdn (q11EdgeS003G031082P08LogArgument / pow2z q11EdgeS003G031082P08LogK) = q11EdgeS003G031082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P08LogArgument = N3.frac (2214021354018483902448457505420251692403841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2214021354018483902448457505420251692403841 : Int) * 1 * (1684506309122428803295376766640746025000000 : Int) = (2214021354018483902448457505420251692403841 : Int) * 1684506309122428803295376766640746025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P08LogArgument / pow2z q11EdgeS003G031082P08LogK) = N3.frac (2214021354018483902448457505420251692403841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1684506309122428803295376766640746025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1445136898392 : Int) * 1684506309122428803295376766640746025000000 ≤ (2214021354018483902448457505420251692403841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 744458176631254548719997773063180464687616 rfl
  have hInt18 : (2214021354018483902448457505420251692403841 : Int) * 1099511627776 < ((1445136898392 : Int)+1) * 1684506309122428803295376766640746025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 940048132491174254575378993577565560312383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082P08LogArgument / pow2z q11EdgeS003G031082P08LogK)) = N3.frac (1445136898392) 1099511627776 := root129_rdn_cert (1445136898392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P08LogDown = N3.frac (180642112299) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1445136898392 : Int) * 137438953472 = (180642112299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082P08LogArgument / pow2z q11EdgeS003G031082P08LogK)) = q11EdgeS003G031082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P08LogUp_exact : rup (q11EdgeS003G031082P08LogArgument / pow2z q11EdgeS003G031082P08LogK) = q11EdgeS003G031082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P08LogArgument = N3.frac (2214021354018483902448457505420251692403841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2214021354018483902448457505420251692403841 : Int) * 1 * (1684506309122428803295376766640746025000000 : Int) = (2214021354018483902448457505420251692403841 : Int) * 1684506309122428803295376766640746025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P08LogArgument / pow2z q11EdgeS003G031082P08LogK) = N3.frac (2214021354018483902448457505420251692403841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1684506309122428803295376766640746025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1445136898393 : Int)-1) * 1684506309122428803295376766640746025000000 < (2214021354018483902448457505420251692403841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 744458176631254548719997773063180464687615 rfl
  have hInt18 : (2214021354018483902448457505420251692403841 : Int) * 1099511627776 ≤ (1445136898393 : Int) * 1684506309122428803295376766640746025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 940048132491174254575378993577565560312384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082P08LogArgument / pow2z q11EdgeS003G031082P08LogK)) = N3.frac (1445136898393) 1099511627776 := root129_rup_cert (1445136898393 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P08LogUp = N3.frac (1445136898393) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1445136898393 : Int) * 1099511627776 = (1445136898393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082P08LogArgument / pow2z q11EdgeS003G031082P08LogK)) = q11EdgeS003G031082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P08LogY_exact : logCoordinate q11EdgeS003G031082P08LogDown = q11EdgeS003G031082P08LogY := by
  have hBridge1 : q11EdgeS003G031082P08LogDown = N3.frac (180642112299) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((180642112299 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (43203158827 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082P08LogDown - (1 : Rat)) = N3.frac (43203158827) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((180642112299 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (318081065771 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082P08LogDown + (1 : Rat)) = N3.frac (318081065771) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43203158827 : Int) * 137438953472 * (318081065771 : Int) = (43203158827 : Int) * 137438953472 * (318081065771 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082P08LogDown - (1 : Rat)) / (q11EdgeS003G031082P08LogDown + (1 : Rat))) = N3.frac (43203158827) (318081065771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082P08LogDown = ((q11EdgeS003G031082P08LogDown - (1 : Rat)) / (q11EdgeS003G031082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082P08LogDown = N3.frac (43203158827) (318081065771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt23 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43203158827 : Int) * 318081065771 = (43203158827 : Int) * 318081065771 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082P08LogDown = q11EdgeS003G031082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082P08LogH0 : Rat := ((5280507102974810639828373095970891333168638575097697649297722438064749934577608501750829256078584730605809662765127444 : Rat) / 5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495)
def q11EdgeS003G031082P08LogH1 : Rat := ((17483598433951165837995791078208899598738852992114699778022544754524294921020959718303685881381 : Rat) / 51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695)
def q11EdgeS003G031082P08LogH2 : Rat := ((103903416268260942979777235746129076943280909109784219625186559918943904 : Rat) / 512663155355648446806629131902045612569745609242325157346756902640069895)
def q11EdgeS003G031082P08LogH3 : Rat := ((146881939381907256018887612544408745557689651465 : Rat) / 1013412988374566767521817706496334919385779285619)
def q11EdgeS003G031082P08LogH4 : Rat := ((1129729824815846398212212 : Rat) / 10016380875799507554619659)
def q11EdgeS003G031082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P08LogP1 : Rat := ((1866512932630988015929 : Rat) / 101175564402015227824441)
def q11EdgeS003G031082P08LogP2 : Rat := ((3483870527678731207735146863902015957733041 : Rat) / 10236494832066330985068865722185201205916962481)
def q11EdgeS003G031082P08LogP3 : Rat := ((6502689395524296292603150935093251023352046070419480265237610089 : Rat) / 1035683142132623124861877034145546692060092139883485166357084651798121)
def q11EdgeS003G031082P08LogP4 : Rat := ((12137353853628481030227861214683038308117039500920998976641378153205821207807823107681 : Rat) / 104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361)
def q11EdgeS003G031082P08LogP5 : Rat := ((22654527935716119793166223386656611305781877062672142230863359761704525159108708515942783736932233110250649 : Rat) / 10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201)
def q11EdgeS003G031082P08LogP6 : Rat := ((42284969374664137908771539660867842393183734089377584483870679933462497817136634604112801045563622282973416171257245724394587921 : Rat) / 1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641)
theorem q11EdgeS003G031082P08LogH6_exact : hsum (q11EdgeS003G031082P08LogY ^ 2) 6 0 = q11EdgeS003G031082P08LogH6 := by
  have hBridge1 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt2 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge6 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge8 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082P08LogH5_exact : hsum (q11EdgeS003G031082P08LogY ^ 2) 5 1 = q11EdgeS003G031082P08LogH5 := by
  have hBridge1 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt2 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge6 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge8 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1866512932630988015929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 101175564402015227824441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH6)) = q11EdgeS003G031082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 5 0 q11EdgeS003G031082P08LogH6 q11EdgeS003G031082P08LogH5 q11EdgeS003G031082P08LogH6_exact hBridge32
theorem q11EdgeS003G031082P08LogH4_exact : hsum (q11EdgeS003G031082P08LogY ^ 2) 4 2 = q11EdgeS003G031082P08LogH4 := by
  have hBridge1 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt2 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge6 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge8 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P08LogH4 = N3.frac (1129729824815846398212212) (10016380875799507554619659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1112931208422167506068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1866512932630988015929 : Int) * (1 : Int) * (1112931208422167506068851 : Int) = (1866512932630988015929 : Int) * 101175564402015227824441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH5) = N3.frac (1866512932630988015929) (1112931208422167506068851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1112931208422167506068851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10016380875799507554619659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1112931208422167506068851 + (1866512932630988015929 : Int) * 9) * (10016380875799507554619659 : Int) = (1129729824815846398212212 : Int) * 9 * 1112931208422167506068851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH5)) = N3.frac (1129729824815846398212212) (10016380875799507554619659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10016380875799507554619659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10016380875799507554619659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1129729824815846398212212 : Int) * 10016380875799507554619659 = (1129729824815846398212212 : Int) * 10016380875799507554619659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH5)) = q11EdgeS003G031082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 4 1 q11EdgeS003G031082P08LogH5 q11EdgeS003G031082P08LogH4 q11EdgeS003G031082P08LogH5_exact hBridge32
theorem q11EdgeS003G031082P08LogH3_exact : hsum (q11EdgeS003G031082P08LogY ^ 2) 3 3 = q11EdgeS003G031082P08LogH3 := by
  have hBridge1 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt2 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge6 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge8 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P08LogH3 = N3.frac (146881939381907256018887612544408745557689651465) (1013412988374566767521817706496334919385779285619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P08LogH4 = N3.frac (1129729824815846398212212) (10016380875799507554619659) := rfl
  have hInt19 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10016380875799507554619659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1013412988374566767521817706496334919385779285619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1866512932630988015929 : Int) * (1129729824815846398212212 : Int) * (1013412988374566767521817706496334919385779285619 : Int) = (2108655328397717801485083044932328502578324948 : Int) * 101175564402015227824441 * 10016380875799507554619659 := rfl
  have hBridge23 : ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH4) = N3.frac (2108655328397717801485083044932328502578324948) (1013412988374566767521817706496334919385779285619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1013412988374566767521817706496334919385779285619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1013412988374566767521817706496334919385779285619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1013412988374566767521817706496334919385779285619 + (2108655328397717801485083044932328502578324948 : Int) * 7) * (1013412988374566767521817706496334919385779285619 : Int) = (146881939381907256018887612544408745557689651465 : Int) * 7 * 1013412988374566767521817706496334919385779285619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH4)) = N3.frac (146881939381907256018887612544408745557689651465) (1013412988374566767521817706496334919385779285619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1013412988374566767521817706496334919385779285619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1013412988374566767521817706496334919385779285619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146881939381907256018887612544408745557689651465 : Int) * 1013412988374566767521817706496334919385779285619 = (146881939381907256018887612544408745557689651465 : Int) * 1013412988374566767521817706496334919385779285619 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH4)) = q11EdgeS003G031082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 3 2 q11EdgeS003G031082P08LogH4 q11EdgeS003G031082P08LogH3 q11EdgeS003G031082P08LogH4_exact hBridge32
theorem q11EdgeS003G031082P08LogH2_exact : hsum (q11EdgeS003G031082P08LogY ^ 2) 2 4 = q11EdgeS003G031082P08LogH2 := by
  have hBridge1 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt2 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge6 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge8 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P08LogH2 = N3.frac (103903416268260942979777235746129076943280909109784219625186559918943904) (512663155355648446806629131902045612569745609242325157346756902640069895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P08LogH3 = N3.frac (146881939381907256018887612544408745557689651465) (1013412988374566767521817706496334919385779285619) := rfl
  have hInt19 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1013412988374566767521817706496334919385779285619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102532631071129689361325826380409122513949121848465031469351380528013979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1866512932630988015929 : Int) * (146881939381907256018887612544408745557689651465 : Int) * (102532631071129689361325826380409122513949121848465031469351380528013979 : Int) = (274157039426250723690281873143990885866357452263837631167035878185985 : Int) * 101175564402015227824441 * 1013412988374566767521817706496334919385779285619 := rfl
  have hBridge23 : ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH3) = N3.frac (274157039426250723690281873143990885866357452263837631167035878185985) (102532631071129689361325826380409122513949121848465031469351380528013979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102532631071129689361325826380409122513949121848465031469351380528013979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (512663155355648446806629131902045612569745609242325157346756902640069895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102532631071129689361325826380409122513949121848465031469351380528013979 + (274157039426250723690281873143990885866357452263837631167035878185985 : Int) * 5) * (512663155355648446806629131902045612569745609242325157346756902640069895 : Int) = (103903416268260942979777235746129076943280909109784219625186559918943904 : Int) * 5 * 102532631071129689361325826380409122513949121848465031469351380528013979 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH3)) = N3.frac (103903416268260942979777235746129076943280909109784219625186559918943904) (512663155355648446806629131902045612569745609242325157346756902640069895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (512663155355648446806629131902045612569745609242325157346756902640069895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (512663155355648446806629131902045612569745609242325157346756902640069895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103903416268260942979777235746129076943280909109784219625186559918943904 : Int) * 512663155355648446806629131902045612569745609242325157346756902640069895 = (103903416268260942979777235746129076943280909109784219625186559918943904 : Int) * 512663155355648446806629131902045612569745609242325157346756902640069895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH3)) = q11EdgeS003G031082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 2 3 q11EdgeS003G031082P08LogH3 q11EdgeS003G031082P08LogH2 q11EdgeS003G031082P08LogH3_exact hBridge32
theorem q11EdgeS003G031082P08LogH1_exact : hsum (q11EdgeS003G031082P08LogY ^ 2) 1 5 = q11EdgeS003G031082P08LogH1 := by
  have hBridge1 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt2 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge6 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge8 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P08LogH1 = N3.frac (17483598433951165837995791078208899598738852992114699778022544754524294921020959718303685881381) (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P08LogH2 = N3.frac (103903416268260942979777235746129076943280909109784219625186559918943904) (512663155355648446806629131902045612569745609242325157346756902640069895) := rfl
  have hInt19 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (512663155355648446806629131902045612569745609242325157346756902640069895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1866512932630988015929 : Int) * (103903416268260942979777235746129076943280909109784219625186559918943904 : Int) * (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 : Int) = (193937070209250041701623778625414830209706929564505854566825033383911720078297817046009446816 : Int) * 101175564402015227824441 * 512663155355648446806629131902045612569745609242325157346756902640069895 := rfl
  have hBridge23 : ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH2) = N3.frac (193937070209250041701623778625414830209706929564505854566825033383911720078297817046009446816) (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 + (193937070209250041701623778625414830209706929564505854566825033383911720078297817046009446816 : Int) * 3) * (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 : Int) = (17483598433951165837995791078208899598738852992114699778022544754524294921020959718303685881381 : Int) * 3 * 51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH2)) = N3.frac (17483598433951165837995791078208899598738852992114699778022544754524294921020959718303685881381) (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17483598433951165837995791078208899598738852992114699778022544754524294921020959718303685881381 : Int) * 51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 = (17483598433951165837995791078208899598738852992114699778022544754524294921020959718303685881381 : Int) * 51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH2)) = q11EdgeS003G031082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 1 4 q11EdgeS003G031082P08LogH2 q11EdgeS003G031082P08LogH1 q11EdgeS003G031082P08LogH2_exact hBridge32
theorem q11EdgeS003G031082P08LogH0_exact : hsum (q11EdgeS003G031082P08LogY ^ 2) 0 6 = q11EdgeS003G031082P08LogH0 := by
  have hBridge1 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt2 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge6 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge8 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P08LogH0 = N3.frac (5280507102974810639828373095970891333168638575097697649297722438064749934577608501750829256078584730605809662765127444) (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P08LogH1 = N3.frac (17483598433951165837995791078208899598738852992114699778022544754524294921020959718303685881381) (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695) := rfl
  have hInt19 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1866512932630988015929 : Int) * (17483598433951165837995791078208899598738852992114699778022544754524294921020959718303685881381 : Int) * (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 : Int) = (32633362585896739980233978693240543352827513225427574243076268666798304211956431155707573928539328018872246832517949 : Int) * 101175564402015227824441 * 51868984091225747388882501898750454305587438187650581770367159163421149602827985703773029303695 := rfl
  have hBridge23 : ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH1) = N3.frac (32633362585896739980233978693240543352827513225427574243076268666798304211956431155707573928539328018872246832517949) (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 + (32633362585896739980233978693240543352827513225427574243076268666798304211956431155707573928539328018872246832517949 : Int) * 1) * (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 : Int) = (5280507102974810639828373095970891333168638575097697649297722438064749934577608501750829256078584730605809662765127444 : Int) * 1 * 5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH1)) = N3.frac (5280507102974810639828373095970891333168638575097697649297722438064749934577608501750829256078584730605809662765127444) (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5280507102974810639828373095970891333168638575097697649297722438064749934577608501750829256078584730605809662765127444 : Int) * 5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 = (5280507102974810639828373095970891333168638575097697649297722438064749934577608501750829256078584730605809662765127444 : Int) * 5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P08LogY ^ 2) * q11EdgeS003G031082P08LogH1)) = q11EdgeS003G031082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 0 5 q11EdgeS003G031082P08LogH1 q11EdgeS003G031082P08LogH0 q11EdgeS003G031082P08LogH1_exact hBridge32
theorem q11EdgeS003G031082P08LogP0_exact : (q11EdgeS003G031082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P08LogP0 := by
  have hBridge1 : q11EdgeS003G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082P08LogP1_exact : (q11EdgeS003G031082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P08LogP1 := by
  have hBridge1 : q11EdgeS003G031082P08LogP1 = N3.frac (1866512932630988015929) (101175564402015227824441) := rfl
  have hBridge2 : q11EdgeS003G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt4 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge8 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge10 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1866512932630988015929 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 1 * 101175564402015227824441 := rfl
  have hBridge15 : (q11EdgeS003G031082P08LogP0 * (q11EdgeS003G031082P08LogY ^ 2)) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1866512932630988015929 : Int) * 101175564402015227824441 = (1866512932630988015929 : Int) * 101175564402015227824441 := rfl
  have hBridge19 : (q11EdgeS003G031082P08LogP0 * (q11EdgeS003G031082P08LogY ^ 2)) = q11EdgeS003G031082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 0 q11EdgeS003G031082P08LogP0 q11EdgeS003G031082P08LogP1 q11EdgeS003G031082P08LogP0_exact hBridge19
theorem q11EdgeS003G031082P08LogP2_exact : (q11EdgeS003G031082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P08LogP2 := by
  have hBridge1 : q11EdgeS003G031082P08LogP2 = N3.frac (3483870527678731207735146863902015957733041) (10236494832066330985068865722185201205916962481) := rfl
  have hBridge2 : q11EdgeS003G031082P08LogP1 = N3.frac (1866512932630988015929) (101175564402015227824441) := rfl
  have hBridge3 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt4 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge8 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge10 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge9.trans hBridge8
  have hInt11 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10236494832066330985068865722185201205916962481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1866512932630988015929 : Int) * (1866512932630988015929 : Int) * (10236494832066330985068865722185201205916962481 : Int) = (3483870527678731207735146863902015957733041 : Int) * 101175564402015227824441 * 101175564402015227824441 := rfl
  have hBridge15 : (q11EdgeS003G031082P08LogP1 * (q11EdgeS003G031082P08LogY ^ 2)) = N3.frac (3483870527678731207735146863902015957733041) (10236494832066330985068865722185201205916962481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10236494832066330985068865722185201205916962481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10236494832066330985068865722185201205916962481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3483870527678731207735146863902015957733041 : Int) * 10236494832066330985068865722185201205916962481 = (3483870527678731207735146863902015957733041 : Int) * 10236494832066330985068865722185201205916962481 := rfl
  have hBridge19 : (q11EdgeS003G031082P08LogP1 * (q11EdgeS003G031082P08LogY ^ 2)) = q11EdgeS003G031082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 1 q11EdgeS003G031082P08LogP1 q11EdgeS003G031082P08LogP2 q11EdgeS003G031082P08LogP1_exact hBridge19
theorem q11EdgeS003G031082P08LogP3_exact : (q11EdgeS003G031082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P08LogP3 := by
  have hBridge1 : q11EdgeS003G031082P08LogP3 = N3.frac (6502689395524296292603150935093251023352046070419480265237610089) (1035683142132623124861877034145546692060092139883485166357084651798121) := rfl
  have hBridge2 : q11EdgeS003G031082P08LogP2 = N3.frac (3483870527678731207735146863902015957733041) (10236494832066330985068865722185201205916962481) := rfl
  have hBridge3 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt4 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge8 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge10 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge9.trans hBridge8
  have hInt11 : (10236494832066330985068865722185201205916962481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035683142132623124861877034145546692060092139883485166357084651798121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3483870527678731207735146863902015957733041 : Int) * (1866512932630988015929 : Int) * (1035683142132623124861877034145546692060092139883485166357084651798121 : Int) = (6502689395524296292603150935093251023352046070419480265237610089 : Int) * 10236494832066330985068865722185201205916962481 * 101175564402015227824441 := rfl
  have hBridge15 : (q11EdgeS003G031082P08LogP2 * (q11EdgeS003G031082P08LogY ^ 2)) = N3.frac (6502689395524296292603150935093251023352046070419480265237610089) (1035683142132623124861877034145546692060092139883485166357084651798121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035683142132623124861877034145546692060092139883485166357084651798121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035683142132623124861877034145546692060092139883485166357084651798121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6502689395524296292603150935093251023352046070419480265237610089 : Int) * 1035683142132623124861877034145546692060092139883485166357084651798121 = (6502689395524296292603150935093251023352046070419480265237610089 : Int) * 1035683142132623124861877034145546692060092139883485166357084651798121 := rfl
  have hBridge19 : (q11EdgeS003G031082P08LogP2 * (q11EdgeS003G031082P08LogY ^ 2)) = q11EdgeS003G031082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 2 q11EdgeS003G031082P08LogP2 q11EdgeS003G031082P08LogP3 q11EdgeS003G031082P08LogP2_exact hBridge19
theorem q11EdgeS003G031082P08LogP4_exact : (q11EdgeS003G031082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P08LogP4 := by
  have hBridge1 : q11EdgeS003G031082P08LogP4 = N3.frac (12137353853628481030227861214683038308117039500920998976641378153205821207807823107681) (104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361) := rfl
  have hBridge2 : q11EdgeS003G031082P08LogP3 = N3.frac (6502689395524296292603150935093251023352046070419480265237610089) (1035683142132623124861877034145546692060092139883485166357084651798121) := rfl
  have hBridge3 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt4 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge8 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge10 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge9.trans hBridge8
  have hInt11 : (1035683142132623124861877034145546692060092139883485166357084651798121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6502689395524296292603150935093251023352046070419480265237610089 : Int) * (1866512932630988015929 : Int) * (104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361 : Int) = (12137353853628481030227861214683038308117039500920998976641378153205821207807823107681 : Int) * 1035683142132623124861877034145546692060092139883485166357084651798121 * 101175564402015227824441 := rfl
  have hBridge15 : (q11EdgeS003G031082P08LogP3 * (q11EdgeS003G031082P08LogY ^ 2)) = N3.frac (12137353853628481030227861214683038308117039500920998976641378153205821207807823107681) (104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12137353853628481030227861214683038308117039500920998976641378153205821207807823107681 : Int) * 104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361 = (12137353853628481030227861214683038308117039500920998976641378153205821207807823107681 : Int) * 104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361 := rfl
  have hBridge19 : (q11EdgeS003G031082P08LogP3 * (q11EdgeS003G031082P08LogY ^ 2)) = q11EdgeS003G031082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 3 q11EdgeS003G031082P08LogP3 q11EdgeS003G031082P08LogP4 q11EdgeS003G031082P08LogP3_exact hBridge19
theorem q11EdgeS003G031082P08LogP5_exact : (q11EdgeS003G031082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P08LogP5 := by
  have hBridge1 : q11EdgeS003G031082P08LogP5 = N3.frac (22654527935716119793166223386656611305781877062672142230863359761704525159108708515942783736932233110250649) (10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201) := rfl
  have hBridge2 : q11EdgeS003G031082P08LogP4 = N3.frac (12137353853628481030227861214683038308117039500920998976641378153205821207807823107681) (104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361) := rfl
  have hBridge3 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt4 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge8 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge10 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge9.trans hBridge8
  have hInt11 : (104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12137353853628481030227861214683038308117039500920998976641378153205821207807823107681 : Int) * (1866512932630988015929 : Int) * (10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201 : Int) = (22654527935716119793166223386656611305781877062672142230863359761704525159108708515942783736932233110250649 : Int) * 104785826446920701795722226058081725869873612500304205596701331643275049702682799401561675361 * 101175564402015227824441 := rfl
  have hBridge15 : (q11EdgeS003G031082P08LogP4 * (q11EdgeS003G031082P08LogY ^ 2)) = N3.frac (22654527935716119793166223386656611305781877062672142230863359761704525159108708515942783736932233110250649) (10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22654527935716119793166223386656611305781877062672142230863359761704525159108708515942783736932233110250649 : Int) * 10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201 = (22654527935716119793166223386656611305781877062672142230863359761704525159108708515942783736932233110250649 : Int) * 10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201 := rfl
  have hBridge19 : (q11EdgeS003G031082P08LogP4 * (q11EdgeS003G031082P08LogY ^ 2)) = q11EdgeS003G031082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 4 q11EdgeS003G031082P08LogP4 q11EdgeS003G031082P08LogP5 q11EdgeS003G031082P08LogP4_exact hBridge19
theorem q11EdgeS003G031082P08LogP6_exact : (q11EdgeS003G031082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P08LogP6 := by
  have hBridge1 : q11EdgeS003G031082P08LogP6 = N3.frac (42284969374664137908771539660867842393183734089377584483870679933462497817136634604112801045563622282973416171257245724394587921) (1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641) := rfl
  have hBridge2 : q11EdgeS003G031082P08LogP5 = N3.frac (22654527935716119793166223386656611305781877062672142230863359761704525159108708515942783736932233110250649) (10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201) := rfl
  have hBridge3 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hInt4 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge8 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge10 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge9.trans hBridge8
  have hInt11 : (10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22654527935716119793166223386656611305781877062672142230863359761704525159108708515942783736932233110250649 : Int) * (1866512932630988015929 : Int) * (1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641 : Int) = (42284969374664137908771539660867842393183734089377584483870679933462497817136634604112801045563622282973416171257245724394587921 : Int) * 10601765132098815959289169933894244019829921337115697121322517513935255818920509233525498347777869500175631143298201 * 101175564402015227824441 := rfl
  have hBridge15 : (q11EdgeS003G031082P08LogP5 * (q11EdgeS003G031082P08LogY ^ 2)) = N3.frac (42284969374664137908771539660867842393183734089377584483870679933462497817136634604112801045563622282973416171257245724394587921) (1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42284969374664137908771539660867842393183734089377584483870679933462497817136634604112801045563622282973416171257245724394587921 : Int) * 1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641 = (42284969374664137908771539660867842393183734089377584483870679933462497817136634604112801045563622282973416171257245724394587921 : Int) * 1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641 := rfl
  have hBridge19 : (q11EdgeS003G031082P08LogP5 * (q11EdgeS003G031082P08LogY ^ 2)) = q11EdgeS003G031082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08LogY ^ 2) 5 q11EdgeS003G031082P08LogP5 q11EdgeS003G031082P08LogP6 q11EdgeS003G031082P08LogP5_exact hBridge19
def q11EdgeS003G031082P08LogPositive : QI := ⟨((300538254301 : Rat) / 1099511627776), ((300538254327 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082P08LogPositive_exact : logPos q11EdgeS003G031082P08LogArgument q11EdgeS003G031082P08LogK = q11EdgeS003G031082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082P08LogArgument q11EdgeS003G031082P08LogK q11EdgeS003G031082P08LogDown q11EdgeS003G031082P08LogUp q11EdgeS003G031082P08LogY q11EdgeS003G031082P08LogH0 q11EdgeS003G031082P08LogP6 q11EdgeS003G031082P08LogPositive
    q11EdgeS003G031082P08LogDown_exact q11EdgeS003G031082P08LogUp_exact q11EdgeS003G031082P08LogY_exact q11EdgeS003G031082P08LogH0_exact q11EdgeS003G031082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P08LogDown = N3.frac (180642112299) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G031082P08LogUp = N3.frac (1445136898393) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P08LogY = N3.frac (43203158827) (318081065771) := rfl
  have hBridge7 : q11EdgeS003G031082P08LogH0 = N3.frac (5280507102974810639828373095970891333168638575097697649297722438064749934577608501750829256078584730605809662765127444) (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495) := rfl
  have hBridge8 : q11EdgeS003G031082P08LogP6 = N3.frac (42284969374664137908771539660867842393183734089377584483870679933462497817136634604112801045563622282973416171257245724394587921) (1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (180642112299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180642112298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (318081065771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318081065770 rfl
  have hInt15 : (0 : Int) * 318081065771 ≤ (43203158827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43203158827 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G031082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43203158827 : Int) * (5280507102974810639828373095970891333168638575097697649297722438064749934577608501750829256078584730605809662765127444 : Int) * (1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 : Int) = (228134587056922388252754694886244132035642465535304798584634047501073061933594279258966583929321351309739802789373108960028548188 : Int) * 318081065771 * 5247873740388913899848139117277650789815811061872270075054646169397951630365652070595121682150045402586937415932609495 := rfl
  have hBridge21 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0) = N3.frac (228134587056922388252754694886244132035642465535304798584634047501073061933594279258966583929321351309739802789373108960028548188) (1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (228134587056922388252754694886244132035642465535304798584634047501073061933594279258966583929321351309739802789373108960028548188 : Int) * (1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 : Int) = (456269174113844776505509389772488264071284931070609597169268095002146123867188558517933167858642702619479605578746217920057096376 : Int) * 1 * 1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) = N3.frac (456269174113844776505509389772488264071284931070609597169268095002146123867188558517933167858642702619479605578746217920057096376) (1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (341186337899289559675334109260382578475783192000783599523987446397624754193755622678003935297200216855934656617840136649807891818552880958857082389211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43203158827 : Int) * (42284969374664137908771539660867842393183734089377584483870679933462497817136634604112801045563622282973416171257245724394587921 : Int) * (341186337899289559675334109260382578475783192000783599523987446397624754193755622678003935297200216855934656617840136649807891818552880958857082389211 : Int) = (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667 : Int) * 318081065771 * 1072639570897703233335203138731131192968311528453337551188292815956998235939979585921845660795486874965708116008977708895957319118539130641 := rfl
  have hBridge31 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) = N3.frac (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667) (341186337899289559675334109260382578475783192000783599523987446397624754193755622678003935297200216855934656617840136649807891818552880958857082389211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (318081065771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43203158827 : Int) * (43203158827 : Int) * (101175564402015227824441 : Int) = (1866512932630988015929 : Int) * 318081065771 * 318081065771 := rfl
  have hBridge36 : (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) = N3.frac (1866512932630988015929) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G031082P08LogY ^ 2) = (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogY) := pow_two q11EdgeS003G031082P08LogY
  have hBridge38 : (q11EdgeS003G031082P08LogY ^ 2) = N3.frac (1866512932630988015929) (101175564402015227824441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 101175564402015227824441 - (1866512932630988015929 : Int) * 1) * (101175564402015227824441 : Int) = (99309051469384239808512 : Int) * 1 * 101175564402015227824441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2)) = N3.frac (99309051469384239808512) (101175564402015227824441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (341186337899289559675334109260382578475783192000783599523987446397624754193755622678003935297200216855934656617840136649807891818552880958857082389211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (101175564402015227824441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (334892044253487612150250387913831109760187410276475770901995208249425552486307349311669375140378231390018561725744071063568086509325302521408522289152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (99309051469384239808512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667 : Int) * 101175564402015227824441 * (334892044253487612150250387913831109760187410276475770901995208249425552486307349311669375140378231390018561725744071063568086509325302521408522289152 : Int) = (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667 : Int) * 341186337899289559675334109260382578475783192000783599523987446397624754193755622678003935297200216855934656617840136649807891818552880958857082389211 * (99309051469384239808512 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))) = N3.frac (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667) (334892044253487612150250387913831109760187410276475770901995208249425552486307349311669375140378231390018561725744071063568086509325302521408522289152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (334892044253487612150250387913831109760187410276475770901995208249425552486307349311669375140378231390018561725744071063568086509325302521408522289152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (167446022126743806075125193956915554880093705138237885450997604124712776243153674655834687570189115695009280862872035531784043254662651260704261144576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667 : Int) * (167446022126743806075125193956915554880093705138237885450997604124712776243153674655834687570189115695009280862872035531784043254662651260704261144576 : Int) = (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667 : Int) * 1 * 334892044253487612150250387913831109760187410276475770901995208249425552486307349311669375140378231390018561725744071063568086509325302521408522289152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2)))) = N3.frac (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667) (167446022126743806075125193956915554880093705138237885450997604124712776243153674655834687570189115695009280862872035531784043254662651260704261144576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G031082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G031082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G031082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G031082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1445136898393 : Int) * 137438953472 - (180642112299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G031082P08LogUp - q11EdgeS003G031082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1445136898392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (180642112299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1445136898392 : Int) = (1 : Int) * 1099511627776 * (180642112299 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G031082P08LogUp - q11EdgeS003G031082P08LogDown) / q11EdgeS003G031082P08LogDown) = N3.frac (1) (1445136898392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (167446022126743806075125193956915554880093705138237885450997604124712776243153674655834687570189115695009280862872035531784043254662651260704261144576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((456269174113844776505509389772488264071284931070609597169268095002146123867188558517933167858642702619479605578746217920057096376 : Int) * 167446022126743806075125193956915554880093705138237885450997604124712776243153674655834687570189115695009280862872035531784043254662651260704261144576 - (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667 : Int) * 1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645) * (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) = (76282254030566791835259772544673797982342344252582454764856587956776375528308703812558314835236970543720195671215106437814420868722212370560848531603 : Int) * 1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 * 167446022126743806075125193956915554880093705138237885450997604124712776243153674655834687570189115695009280862872035531784043254662651260704261144576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))))) = N3.frac (76282254030566791835259772544673797982342344252582454764856587956776375528308703812558314835236970543720195671215106437814420868722212370560848531603) (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G031082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((76282254030566791835259772544673797982342344252582454764856587956776375528308703812558314835236970543720195671215106437814420868722212370560848531603 : Int) * 1 + (0 : Int) * 279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960) * (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) = (76282254030566791835259772544673797982342344252582454764856587956776375528308703812558314835236970543720195671215106437814420868722212370560848531603 : Int) * 279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))))) + ((q11EdgeS003G031082P08LogK : Rat) * L2.lo)) = N3.frac (76282254030566791835259772544673797982342344252582454764856587956776375528308703812558314835236970543720195671215106437814420868722212370560848531603) (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (167446022126743806075125193956915554880093705138237885450997604124712776243153674655834687570189115695009280862872035531784043254662651260704261144576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (837230110633719030375625969784577774400468525691189427254988020623563881215768373279173437850945578475046404314360177658920216273313256303521305722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((456269174113844776505509389772488264071284931070609597169268095002146123867188558517933167858642702619479605578746217920057096376 : Int) * 167446022126743806075125193956915554880093705138237885450997604124712776243153674655834687570189115695009280862872035531784043254662651260704261144576 + (1826844247888445619853688464425803111569520646056313996030275804893862085241894827161749610995336837224736836665597019305586050370178728667 : Int) * 1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645) * (837230110633719030375625969784577774400468525691189427254988020623563881215768373279173437850945578475046404314360177658920216273313256303521305722880 : Int) = (228846762109968817984663773832558278591285063873442570755132903830631884633864732290093892777328407741113955385892687680099232799222497615384332881479 : Int) * 1669249272374549901296852045474750323343773095347102888144532014627403060011013657046269234891716748390891813742721144082754095645 * 167446022126743806075125193956915554880093705138237885450997604124712776243153674655834687570189115695009280862872035531784043254662651260704261144576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))))) = N3.frac (228846762109968817984663773832558278591285063873442570755132903830631884633864732290093892777328407741113955385892687680099232799222497615384332881479) (837230110633719030375625969784577774400468525691189427254988020623563881215768373279173437850945578475046404314360177658920216273313256303521305722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (837230110633719030375625969784577774400468525691189427254988020623563881215768373279173437850945578475046404314360177658920216273313256303521305722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1445136898392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((228846762109968817984663773832558278591285063873442570755132903830631884633864732290093892777328407741113955385892687680099232799222497615384332881479 : Int) * 1445136898392 + (1 : Int) * 837230110633719030375625969784577774400468525691189427254988020623563881215768373279173437850945578475046404314360177658920216273313256303521305722880) * (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) = (76282254036849387032833257623345419665729762232091009936822361793319797534494969747018708476128272919029119553833167703852582264303341164950476779373 : Int) * 837230110633719030375625969784577774400468525691189427254988020623563881215768373279173437850945578475046404314360177658920216273313256303521305722880 * 1445136898392 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))))) + ((q11EdgeS003G031082P08LogUp - q11EdgeS003G031082P08LogDown) / q11EdgeS003G031082P08LogDown)) = N3.frac (76282254036849387032833257623345419665729762232091009936822361793319797534494969747018708476128272919029119553833167703852582264303341164950476779373) (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G031082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((76282254036849387032833257623345419665729762232091009936822361793319797534494969747018708476128272919029119553833167703852582264303341164950476779373 : Int) * 1 + (0 : Int) * 279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960) * (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Int) = (76282254036849387032833257623345419665729762232091009936822361793319797534494969747018708476128272919029119553833167703852582264303341164950476779373 : Int) * 279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))))) + ((q11EdgeS003G031082P08LogUp - q11EdgeS003G031082P08LogDown) / q11EdgeS003G031082P08LogDown)) + ((q11EdgeS003G031082P08LogK : Rat) * L2.hi)) = N3.frac (76282254036849387032833257623345419665729762232091009936822361793319797534494969747018708476128272919029119553833167703852582264303341164950476779373) (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (300538254301 : Int) * 279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 ≤ (76282254030566791835259772544673797982342344252582454764856587956776375528308703812558314835236970543720195671215106437814420868722212370560848531603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207158745205611856013408848274542905206946302324644305928085811504437423944876624770923659539073436274669714161063209369191081129296464000435217235968 rfl
  have hInt114 : (76282254030566791835259772544673797982342344252582454764856587956776375528308703812558314835236970543720195671215106437814420868722212370560848531603 : Int) * 1099511627776 < ((300538254301 : Int)+1) * 279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71917958338961154111799808320316352926543206239085503156910195370083869793712832988800819744575089883679087277056849850448990961807954767405218004991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))))) + ((q11EdgeS003G031082P08LogK : Rat) * L2.lo))) = N3.frac (300538254301) 1099511627776 := root129_rdn_cert (300538254301 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((300538254327 : Int)-1) * 279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 < (76282254036849387032833257623345419665729762232091009936822361793319797534494969747018708476128272919029119553833167703852582264303341164950476779373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138027628932989507110674610282018692156849097877390671580516122968565879933905325075926747604390451352216173326975951467800053038530565881527678271487 rfl
  have hInt118 : (76282254036849387032833257623345419665729762232091009936822361793319797534494969747018708476128272919029119553833167703852582264303341164950476779373 : Int) * 1099511627776 ≤ (300538254327 : Int) * 279076703544573010125208656594859258133489508563729809084996006874521293738589457759724479283648526158348801438120059219640072091104418767840435240960 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141049074611583503014534046312840565976640410686339137504479883905955413804684132683797731679258074806132628111144107751840019052573852886312756969472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))))) + ((q11EdgeS003G031082P08LogUp - q11EdgeS003G031082P08LogDown) / q11EdgeS003G031082P08LogDown)) + ((q11EdgeS003G031082P08LogK : Rat) * L2.hi))) = N3.frac (300538254327) 1099511627776 := root129_rup_cert (300538254327 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G031082P08LogPositive.lo = N3.frac (300538254301) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G031082P08LogPositive.hi = N3.frac (300538254327) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (300538254301 : Int) * 1099511627776 = (300538254301 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))))) + ((q11EdgeS003G031082P08LogK : Rat) * L2.lo))) = q11EdgeS003G031082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (300538254327 : Int) * 1099511627776 = (300538254327 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P08LogY * q11EdgeS003G031082P08LogP6) / ((1 : Rat) - (q11EdgeS003G031082P08LogY ^ 2))))) + ((q11EdgeS003G031082P08LogUp - q11EdgeS003G031082P08LogDown) / q11EdgeS003G031082P08LogDown)) + ((q11EdgeS003G031082P08LogK : Rat) * L2.hi))) = q11EdgeS003G031082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G031082P08LogValue : QI := ⟨((300538254301 : Rat) / 1099511627776), ((300538254327 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082P08LogValue_exact : logI q11EdgeS003G031082P08LogArgument = q11EdgeS003G031082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082P08LogArgument q11EdgeS003G031082P08LogK q11EdgeS003G031082P08LogPositive q11EdgeS003G031082P08LogValue q11EdgeS003G031082P08LogK_exact q11EdgeS003G031082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P08LogArgument = N3.frac (2214021354018483902448457505420251692403841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (2214021354018483902448457505420251692403841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2214021354018483902448457505420251692403840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P08LogPositive.lo = N3.frac (300538254301) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G031082P08LogPositive.hi = N3.frac (300538254327) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G031082P08LogValue.lo = N3.frac (300538254301) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G031082P08LogValue.hi = N3.frac (300538254327) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (300538254301 : Int) * 1099511627776 = (300538254301 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G031082P08LogPositive.lo = q11EdgeS003G031082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (300538254327 : Int) * 1099511627776 = (300538254327 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G031082P08LogPositive.hi = q11EdgeS003G031082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082P08AtanMagnitude : Rat := ((1378450972103566721471 : Rat) / 560262680825000000000)
def q11EdgeS003G031082P08AtanReduced : Rat := ((560262680825000000000 : Rat) / 1378450972103566721471)
def q11EdgeS003G031082P08AtanRatio : Rat := ((-257925610453566721471 : Rat) / 3317164625032133442942)
def q11EdgeS003G031082P08AtanDown : Rat := ((-21373088153 : Rat) / 274877906944)
def q11EdgeS003G031082P08AtanUp : Rat := ((-85492352611 : Rat) / 1099511627776)
def q11EdgeS003G031082P08AtanIndex : Nat := 2
theorem q11EdgeS003G031082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082P08AtanArgument = q11EdgeS003G031082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082P08AtanArgument = N3.frac (1378450972103566721471) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (1378450972103566721471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1378450972103566721471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082P08AtanMagnitude = N3.frac (1378450972103566721471) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1378450972103566721471 : Int) * 560262680825000000000 = (1378450972103566721471 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082P08AtanArgument = q11EdgeS003G031082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082P08AtanMagnitude = q11EdgeS003G031082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G031082P08AtanMagnitude = N3.frac (1378450972103566721471) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (1378450972103566721471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818188291278566721470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (1378450972103566721471 : Int) = (560262680825000000000 : Int) * 1 * (1378450972103566721471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082P08AtanMagnitude) = N3.frac (560262680825000000000) (1378450972103566721471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082P08AtanReduced = N3.frac (560262680825000000000) (1378450972103566721471) := rfl
  have hInt14 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 1378450972103566721471 = (560262680825000000000 : Int) * 1378450972103566721471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082P08AtanMagnitude) = q11EdgeS003G031082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082P08AtanIndex_exact : atIdx q11EdgeS003G031082P08AtanReduced = q11EdgeS003G031082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G031082P08AtanReduced = N3.frac (560262680825000000000) (1378450972103566721471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1378450972103566721471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378450972103566721470 rfl
  have hInt12 : (1 : Int) * 1378450972103566721471 ≤ (560262680825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3103650474496433278529 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1378450972103566721471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378450972103566721470 rfl
  have hInt24 : (3 : Int) * 1378450972103566721471 ≤ (560262680825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346748530289299835587 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1378450972103566721471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378450972103566721470 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (560262680825000000000 : Int) * 8 < (5 : Int) * 1378450972103566721471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2410153413917833607354 rfl
  have hBridge37 : q11EdgeS003G031082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G031082P08AtanIndex]
theorem q11EdgeS003G031082P08AtanRatio_exact : (q11EdgeS003G031082P08AtanReduced - (q11EdgeS003G031082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082P08AtanReduced * ((q11EdgeS003G031082P08AtanIndex : Rat) / 4)) = q11EdgeS003G031082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G031082P08AtanReduced = N3.frac (560262680825000000000) (1378450972103566721471) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G031082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G031082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G031082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2756901944207133442942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 2 - (1 : Int) * 1378450972103566721471) * (2756901944207133442942 : Int) = (-257925610453566721471 : Int) * 1378450972103566721471 * 2 := rfl
  have hBridge16 : (q11EdgeS003G031082P08AtanReduced - ((q11EdgeS003G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-257925610453566721471) (2756901944207133442942) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (1 : Int) * (1378450972103566721471 : Int) = (280131340412500000000 : Int) * 1378450972103566721471 * 2 := rfl
  have hBridge22 : (q11EdgeS003G031082P08AtanReduced * ((q11EdgeS003G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (280131340412500000000) (1378450972103566721471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1378450972103566721471 + (280131340412500000000 : Int) * 1) * (1378450972103566721471 : Int) = (1658582312516066721471 : Int) * 1 * 1378450972103566721471 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082P08AtanReduced * ((q11EdgeS003G031082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1658582312516066721471) (1378450972103566721471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2756901944207133442942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1378450972103566721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3317164625032133442942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1658582312516066721471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-257925610453566721471 : Int) * 1378450972103566721471 * (3317164625032133442942 : Int) = (-257925610453566721471 : Int) * 2756901944207133442942 * (1658582312516066721471 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P08AtanReduced - ((q11EdgeS003G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P08AtanReduced * ((q11EdgeS003G031082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-257925610453566721471) (3317164625032133442942) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082P08AtanRatio = N3.frac (-257925610453566721471) (3317164625032133442942) := rfl
  have hInt35 : (3317164625032133442942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3317164625032133442942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-257925610453566721471 : Int) * 3317164625032133442942 = (-257925610453566721471 : Int) * 3317164625032133442942 := rfl
  have hBridge38 : ((q11EdgeS003G031082P08AtanReduced - ((q11EdgeS003G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P08AtanReduced * ((q11EdgeS003G031082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082P08AtanDown_exact : rdn q11EdgeS003G031082P08AtanRatio = q11EdgeS003G031082P08AtanDown := by
  have hBridge1 : q11EdgeS003G031082P08AtanRatio = N3.frac (-257925610453566721471) (3317164625032133442942) := rfl
  have hInt2 : 0 < (3317164625032133442942 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-85492352612 : Int) * 3317164625032133442942 ≤ (-257925610453566721471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380286545032227486008 rfl
  have hInt4 : (-257925610453566721471 : Int) * 1099511627776 < ((-85492352612 : Int)+1) * 3317164625032133442942 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2936878079999905956933 rfl
  have hBridge5 : (rdn q11EdgeS003G031082P08AtanRatio) = N3.frac (-85492352612) 1099511627776 := root129_rdn_cert (-85492352612 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85492352612 : Int) * 274877906944 = (-21373088153 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082P08AtanRatio) = q11EdgeS003G031082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082P08AtanUp_exact : rup q11EdgeS003G031082P08AtanRatio = q11EdgeS003G031082P08AtanUp := by
  have hBridge1 : q11EdgeS003G031082P08AtanRatio = N3.frac (-257925610453566721471) (3317164625032133442942) := rfl
  have hInt2 : 0 < (3317164625032133442942 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-85492352611 : Int)-1) * 3317164625032133442942 < (-257925610453566721471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380286545032227486007 rfl
  have hInt4 : (-257925610453566721471 : Int) * 1099511627776 ≤ (-85492352611 : Int) * 3317164625032133442942 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2936878079999905956934 rfl
  have hBridge5 : (rup q11EdgeS003G031082P08AtanRatio) = N3.frac (-85492352611) 1099511627776 := root129_rup_cert (-85492352611 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P08AtanUp = N3.frac (-85492352611) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85492352611 : Int) * 1099511627776 = (-85492352611 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082P08AtanRatio) = q11EdgeS003G031082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082P08AtanH0 : Rat := ((8515862770010512155109471257171260379179356304896560809615126399149470786163238256059626081106663455683708985500460213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G031082P08AtanH1 : Rat := ((37508457040448156621486824178357676864452861997020748026456609884315397526841957829598390740603 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G031082P08AtanH2 : Rat := ((297647009608997478023132505749760255504339975490351975899256628442624853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G031082P08AtanH3 : Rat := ((562545538957739471020088316034103064811635313759 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G031082P08AtanH4 : Rat := ((827025220910294377047815 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G031082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P08AtanP1 : Rat := ((456808897195908951409 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G031082P08AtanP2 : Rat := ((208674368557342513049524088988173923085281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G031082P08AtanP3 : Rat := ((95324308173732291367365377284806739008909207618412218792110929 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G031082P08AtanP4 : Rat := ((43544992092805617650913060793124835171664844091763021331155077763210849661998848961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G031082P08AtanP5 : Rat := ((19891739816319109574532071310656260689478779418152054674479185292069866039887007763398142591914479136049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G031082P08AtanP6 : Rat := ((9086723728800684933879865809421381014016741050229076908699910854525112376384564880069705549031146818228283637300767841243041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G031082P08AtanH6_exact : hsum (-q11EdgeS003G031082P08AtanDown ^ 2) 6 0 = q11EdgeS003G031082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge8 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (-456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082P08AtanH5_exact : hsum (-q11EdgeS003G031082P08AtanDown ^ 2) 5 1 = q11EdgeS003G031082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge8 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (-456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-456808897195908951409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH6)) = q11EdgeS003G031082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P08AtanDown ^ 2) 5 0 q11EdgeS003G031082P08AtanH6 q11EdgeS003G031082P08AtanH5 q11EdgeS003G031082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_551122bf7c98b92f : q11EdgeS003G031082P08AtanH4 = N3.frac (827025220910294377047815) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanH4_exact : hsum (-q11EdgeS003G031082P08AtanDown ^ 2) 4 2 = q11EdgeS003G031082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge8 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (-456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P08AtanH4 = N3.frac (827025220910294377047815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_551122bf7c98b92f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-456808897195908951409 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-456808897195908951409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH5) = N3.frac (-456808897195908951409) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-456808897195908951409 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827025220910294377047815 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH5)) = N3.frac (827025220910294377047815) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827025220910294377047815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827025220910294377047815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH5)) = q11EdgeS003G031082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P08AtanDown ^ 2) 4 1 q11EdgeS003G031082P08AtanH5 q11EdgeS003G031082P08AtanH4 q11EdgeS003G031082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_609dd66905b40337 : q11EdgeS003G031082P08AtanH3 = N3.frac (562545538957739471020088316034103064811635313759) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanH3_exact : hsum (-q11EdgeS003G031082P08AtanDown ^ 2) 3 3 = q11EdgeS003G031082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge8 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (-456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P08AtanH3 = N3.frac (562545538957739471020088316034103064811635313759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_609dd66905b40337
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P08AtanH4 = N3.frac (827025220910294377047815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_551122bf7c98b92f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-456808897195908951409 : Int) * (827025220910294377047815 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-377792479117234554141846838271001313704621335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH4) = N3.frac (-377792479117234554141846838271001313704621335) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-377792479117234554141846838271001313704621335 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562545538957739471020088316034103064811635313759 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH4)) = N3.frac (562545538957739471020088316034103064811635313759) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562545538957739471020088316034103064811635313759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562545538957739471020088316034103064811635313759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH4)) = q11EdgeS003G031082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P08AtanDown ^ 2) 3 2 q11EdgeS003G031082P08AtanH4 q11EdgeS003G031082P08AtanH3 q11EdgeS003G031082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_73ce7bc77d28004d : q11EdgeS003G031082P08AtanH2 = N3.frac (297647009608997478023132505749760255504339975490351975899256628442624853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanH2_exact : hsum (-q11EdgeS003G031082P08AtanDown ^ 2) 2 4 = q11EdgeS003G031082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge8 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (-456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P08AtanH2 = N3.frac (297647009608997478023132505749760255504339975490351975899256628442624853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_73ce7bc77d28004d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P08AtanH3 = N3.frac (562545538957739471020088316034103064811635313759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_609dd66905b40337
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-456808897195908951409 : Int) * (562545538957739471020088316034103064811635313759 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-256975807273763204027071507022681880989736373355578354244040400136431 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH3) = N3.frac (-256975807273763204027071507022681880989736373355578354244040400136431) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-256975807273763204027071507022681880989736373355578354244040400136431 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297647009608997478023132505749760255504339975490351975899256628442624853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH3)) = N3.frac (297647009608997478023132505749760255504339975490351975899256628442624853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297647009608997478023132505749760255504339975490351975899256628442624853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297647009608997478023132505749760255504339975490351975899256628442624853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH3)) = q11EdgeS003G031082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P08AtanDown ^ 2) 2 3 q11EdgeS003G031082P08AtanH3 q11EdgeS003G031082P08AtanH2 q11EdgeS003G031082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_53057199e9723e9e : q11EdgeS003G031082P08AtanH1 = N3.frac (37508457040448156621486824178357676864452861997020748026456609884315397526841957829598390740603) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanH1_exact : hsum (-q11EdgeS003G031082P08AtanDown ^ 2) 1 5 = q11EdgeS003G031082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge8 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (-456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P08AtanH1 = N3.frac (37508457040448156621486824178357676864452861997020748026456609884315397526841957829598390740603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_53057199e9723e9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P08AtanH2 = N3.frac (297647009608997478023132505749760255504339975490351975899256628442624853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_73ce7bc77d28004d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-456808897195908951409 : Int) * (297647009608997478023132505749760255504339975490351975899256628442624853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-135967802213146252754052143447631551778273917925753885299265619753568892784504500670792767877 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH2) = N3.frac (-135967802213146252754052143447631551778273917925753885299265619753568892784504500670792767877) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-135967802213146252754052143447631551778273917925753885299265619753568892784504500670792767877 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37508457040448156621486824178357676864452861997020748026456609884315397526841957829598390740603 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH2)) = N3.frac (37508457040448156621486824178357676864452861997020748026456609884315397526841957829598390740603) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37508457040448156621486824178357676864452861997020748026456609884315397526841957829598390740603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37508457040448156621486824178357676864452861997020748026456609884315397526841957829598390740603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH2)) = q11EdgeS003G031082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P08AtanDown ^ 2) 1 4 q11EdgeS003G031082P08AtanH2 q11EdgeS003G031082P08AtanH1 q11EdgeS003G031082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e5f0855054effaf8 : q11EdgeS003G031082P08AtanH0 = N3.frac (8515862770010512155109471257171260379179356304896560809615126399149470786163238256059626081106663455683708985500460213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanH0_exact : hsum (-q11EdgeS003G031082P08AtanDown ^ 2) 0 6 = q11EdgeS003G031082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge8 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (-456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P08AtanH0 = N3.frac (8515862770010512155109471257171260379179356304896560809615126399149470786163238256059626081106663455683708985500460213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e5f0855054effaf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P08AtanH1 = N3.frac (37508457040448156621486824178357676864452861997020748026456609884315397526841957829598390740603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_53057199e9723e9e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-456808897195908951409 : Int) * (37508457040448156621486824178357676864452861997020748026456609884315397526841957829598390740603 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-17134196896167249299708364516090985483224730863612484412425891207493334976626416974775954716851087778476388650359627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH1) = N3.frac (-17134196896167249299708364516090985483224730863612484412425891207493334976626416974775954716851087778476388650359627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-17134196896167249299708364516090985483224730863612484412425891207493334976626416974775954716851087778476388650359627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8515862770010512155109471257171260379179356304896560809615126399149470786163238256059626081106663455683708985500460213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH1)) = N3.frac (8515862770010512155109471257171260379179356304896560809615126399149470786163238256059626081106663455683708985500460213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8515862770010512155109471257171260379179356304896560809615126399149470786163238256059626081106663455683708985500460213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8515862770010512155109471257171260379179356304896560809615126399149470786163238256059626081106663455683708985500460213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P08AtanDown ^ 2)) * q11EdgeS003G031082P08AtanH1)) = q11EdgeS003G031082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P08AtanDown ^ 2) 0 5 q11EdgeS003G031082P08AtanH1 q11EdgeS003G031082P08AtanH0 q11EdgeS003G031082P08AtanH1_exact hBridge33
theorem q11EdgeS003G031082P08AtanP0_exact : (q11EdgeS003G031082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62c1d7457f0c3c7a : q11EdgeS003G031082P08AtanP1 = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanP1_exact : (q11EdgeS003G031082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G031082P08AtanP1 = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_62c1d7457f0c3c7a
  have hBridge2 : q11EdgeS003G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge10 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (456808897195908951409 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P08AtanP0 * (q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (456808897195908951409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (456808897195908951409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P08AtanP0 * (q11EdgeS003G031082P08AtanDown ^ 2)) = q11EdgeS003G031082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08AtanDown ^ 2) 0 q11EdgeS003G031082P08AtanP0 q11EdgeS003G031082P08AtanP1 q11EdgeS003G031082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7d555f50a7e969e : q11EdgeS003G031082P08AtanP2 = N3.frac (208674368557342513049524088988173923085281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanP2_exact : (q11EdgeS003G031082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G031082P08AtanP2 = N3.frac (208674368557342513049524088988173923085281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e7d555f50a7e969e
  have hBridge2 : q11EdgeS003G031082P08AtanP1 = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_62c1d7457f0c3c7a
  have hBridge3 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge10 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (456808897195908951409 : Int) * (456808897195908951409 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (208674368557342513049524088988173923085281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P08AtanP1 * (q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (208674368557342513049524088988173923085281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208674368557342513049524088988173923085281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (208674368557342513049524088988173923085281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P08AtanP1 * (q11EdgeS003G031082P08AtanDown ^ 2)) = q11EdgeS003G031082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08AtanDown ^ 2) 1 q11EdgeS003G031082P08AtanP1 q11EdgeS003G031082P08AtanP2 q11EdgeS003G031082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21c129d88d1b70d3 : q11EdgeS003G031082P08AtanP3 = N3.frac (95324308173732291367365377284806739008909207618412218792110929) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanP3_exact : (q11EdgeS003G031082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G031082P08AtanP3 = N3.frac (95324308173732291367365377284806739008909207618412218792110929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21c129d88d1b70d3
  have hBridge2 : q11EdgeS003G031082P08AtanP2 = N3.frac (208674368557342513049524088988173923085281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e7d555f50a7e969e
  have hBridge3 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge10 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208674368557342513049524088988173923085281 : Int) * (456808897195908951409 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (95324308173732291367365377284806739008909207618412218792110929 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P08AtanP2 * (q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (95324308173732291367365377284806739008909207618412218792110929) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95324308173732291367365377284806739008909207618412218792110929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (95324308173732291367365377284806739008909207618412218792110929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P08AtanP2 * (q11EdgeS003G031082P08AtanDown ^ 2)) = q11EdgeS003G031082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08AtanDown ^ 2) 2 q11EdgeS003G031082P08AtanP2 q11EdgeS003G031082P08AtanP3 q11EdgeS003G031082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_489c7afdeb63fa3a : q11EdgeS003G031082P08AtanP4 = N3.frac (43544992092805617650913060793124835171664844091763021331155077763210849661998848961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanP4_exact : (q11EdgeS003G031082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G031082P08AtanP4 = N3.frac (43544992092805617650913060793124835171664844091763021331155077763210849661998848961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_489c7afdeb63fa3a
  have hBridge2 : q11EdgeS003G031082P08AtanP3 = N3.frac (95324308173732291367365377284806739008909207618412218792110929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21c129d88d1b70d3
  have hBridge3 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge10 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95324308173732291367365377284806739008909207618412218792110929 : Int) * (456808897195908951409 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (43544992092805617650913060793124835171664844091763021331155077763210849661998848961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P08AtanP3 * (q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (43544992092805617650913060793124835171664844091763021331155077763210849661998848961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43544992092805617650913060793124835171664844091763021331155077763210849661998848961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (43544992092805617650913060793124835171664844091763021331155077763210849661998848961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P08AtanP3 * (q11EdgeS003G031082P08AtanDown ^ 2)) = q11EdgeS003G031082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08AtanDown ^ 2) 3 q11EdgeS003G031082P08AtanP3 q11EdgeS003G031082P08AtanP4 q11EdgeS003G031082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_60fda2278f063d9b : q11EdgeS003G031082P08AtanP5 = N3.frac (19891739816319109574532071310656260689478779418152054674479185292069866039887007763398142591914479136049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanP5_exact : (q11EdgeS003G031082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G031082P08AtanP5 = N3.frac (19891739816319109574532071310656260689478779418152054674479185292069866039887007763398142591914479136049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_60fda2278f063d9b
  have hBridge2 : q11EdgeS003G031082P08AtanP4 = N3.frac (43544992092805617650913060793124835171664844091763021331155077763210849661998848961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_489c7afdeb63fa3a
  have hBridge3 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge10 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43544992092805617650913060793124835171664844091763021331155077763210849661998848961 : Int) * (456808897195908951409 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (19891739816319109574532071310656260689478779418152054674479185292069866039887007763398142591914479136049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P08AtanP4 * (q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (19891739816319109574532071310656260689478779418152054674479185292069866039887007763398142591914479136049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19891739816319109574532071310656260689478779418152054674479185292069866039887007763398142591914479136049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (19891739816319109574532071310656260689478779418152054674479185292069866039887007763398142591914479136049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P08AtanP4 * (q11EdgeS003G031082P08AtanDown ^ 2)) = q11EdgeS003G031082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08AtanDown ^ 2) 4 q11EdgeS003G031082P08AtanP4 q11EdgeS003G031082P08AtanP5 q11EdgeS003G031082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49ffdc68ea70b4b6 : q11EdgeS003G031082P08AtanP6 = N3.frac (9086723728800684933879865809421381014016741050229076908699910854525112376384564880069705549031146818228283637300767841243041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanP6_exact : (q11EdgeS003G031082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G031082P08AtanP6 = N3.frac (9086723728800684933879865809421381014016741050229076908699910854525112376384564880069705549031146818228283637300767841243041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_49ffdc68ea70b4b6
  have hBridge2 : q11EdgeS003G031082P08AtanP5 = N3.frac (19891739816319109574532071310656260689478779418152054674479185292069866039887007763398142591914479136049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_60fda2278f063d9b
  have hBridge3 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21373088153 : Int) * (-21373088153 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (456808897195908951409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P08AtanDown ^ 2) = (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanDown) := pow_two q11EdgeS003G031082P08AtanDown
  have hBridge10 : (q11EdgeS003G031082P08AtanDown ^ 2) = N3.frac (456808897195908951409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19891739816319109574532071310656260689478779418152054674479185292069866039887007763398142591914479136049 : Int) * (456808897195908951409 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9086723728800684933879865809421381014016741050229076908699910854525112376384564880069705549031146818228283637300767841243041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P08AtanP5 * (q11EdgeS003G031082P08AtanDown ^ 2)) = N3.frac (9086723728800684933879865809421381014016741050229076908699910854525112376384564880069705549031146818228283637300767841243041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9086723728800684933879865809421381014016741050229076908699910854525112376384564880069705549031146818228283637300767841243041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9086723728800684933879865809421381014016741050229076908699910854525112376384564880069705549031146818228283637300767841243041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P08AtanP5 * (q11EdgeS003G031082P08AtanDown ^ 2)) = q11EdgeS003G031082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P08AtanDown ^ 2) 5 q11EdgeS003G031082P08AtanP5 q11EdgeS003G031082P08AtanP6 q11EdgeS003G031082P08AtanP5_exact hBridge19
def q11EdgeS003G031082P08AtanSeries : QI := ⟨((-178780008709859830406239262639274544303646622525014759518976717134482236668428893486771168010536327096136366282320926576240041469102400046674516350823297 : Rat) / (45045 * 2 ^ 494)), ((-178780008707763095700105309582292583632459033956068188341356327308216952925718705238829410603896888215466546096401822975437705466706356672412387533952127 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G031082P08AtanShifted : QI := ⟨((84821676791925413370774689910415465041349179926546959962663205334910441336078030076654416564361594173513243964327724148931276543956459114006068602886545516240116684367 : Rat) / (4295825958251953125 * 2 ^ 494)), ((16964335358425074714950032613868106443601046419241392319398345004347199383677278472651621992306371735281500907902879684153693623598668898756898631471006927586127818429 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G031082P08AtanPositive : QI := ⟨((52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259 : Rat) / (859165191650390625 * 2 ^ 494)), ((260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G031082P08AtanValue : QI := ⟨((651321786735 : Rat) / 549755813888), ((40707611671 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_7102a5f98f6944ac : q11EdgeS003G031082P08AtanSeries.lo = N3.frac (-178780008709859830406239262639274544303646622525014759518976717134482236668428893486771168010536327096136366282320926576240041469102400046674516350823297) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ee2e1be720900d8 : q11EdgeS003G031082P08AtanSeries.hi = N3.frac (-178780008707763095700105309582292583632459033956068188341356327308216952925718705238829410603896888215466546096401822975437705466706356672412387533952127) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanSeries_exact : atser q11EdgeS003G031082P08AtanRatio = q11EdgeS003G031082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082P08AtanRatio q11EdgeS003G031082P08AtanDown q11EdgeS003G031082P08AtanUp q11EdgeS003G031082P08AtanH0 q11EdgeS003G031082P08AtanP6 q11EdgeS003G031082P08AtanSeries
    q11EdgeS003G031082P08AtanDown_exact q11EdgeS003G031082P08AtanUp_exact q11EdgeS003G031082P08AtanH0_exact q11EdgeS003G031082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P08AtanDown = N3.frac (-21373088153) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G031082P08AtanUp = N3.frac (-85492352611) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P08AtanH0 = N3.frac (8515862770010512155109471257171260379179356304896560809615126399149470786163238256059626081106663455683708985500460213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e5f0855054effaf8
  have hBridge7 : q11EdgeS003G031082P08AtanP6 = N3.frac (9086723728800684933879865809421381014016741050229076908699910854525112376384564880069705549031146818228283637300767841243041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_49ffdc68ea70b4b6
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21373088153 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21373088152 rfl
  have hBridge11 : q11EdgeS003G031082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-21373088153 : Int) * (8515862770010512155109471257171260379179356304896560809615126399149470786163238256059626081106663455683708985500460213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-182010285682285441027832738544741081502316588102350539730429146531259103335965103894704374655710645834031521033099534954518156589 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanH0) = N3.frac (-182010285682285441027832738544741081502316588102350539730429146531259103335965103894704374655710645834031521033099534954518156589) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G031082P08AtanDown) = N3.frac (21373088153) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21373088153) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21373088153 : Int) * (9086723728800684933879865809421381014016741050229076908699910854525112376384564880069705549031146818228283637300767841243041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (194211347277613904058593348256573874335580335084319861613459927317006785772698620610277689484195964688678573457916790045475024390793273 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G031082P08AtanDown) * q11EdgeS003G031082P08AtanP6) = N3.frac (194211347277613904058593348256573874335580335084319861613459927317006785772698620610277689484195964688678573457916790045475024390793273) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (194211347277613904058593348256573874335580335084319861613459927317006785772698620610277689484195964688678573457916790045475024390793273 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (194211347277613904058593348256573874335580335084319861613459927317006785772698620610277689484195964688678573457916790045475024390793273 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G031082P08AtanDown) * q11EdgeS003G031082P08AtanP6) / (13 : Rat)) = N3.frac (194211347277613904058593348256573874335580335084319861613459927317006785772698620610277689484195964688678573457916790045475024390793273) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-182010285682285441027832738544741081502316588102350539730429146531259103335965103894704374655710645834031521033099534954518156589 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (194211347277613904058593348256573874335580335084319861613459927317006785772698620610277689484195964688678573457916790045475024390793273 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-178780008709859830406239262639274544303646622525014759518976717134482236668428893486771168010536327096136366282320926576240041469102400046674516350823297 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanH0) - (((-q11EdgeS003G031082P08AtanDown) * q11EdgeS003G031082P08AtanP6) / (13 : Rat))) = N3.frac (-178780008709859830406239262639274544303646622525014759518976717134482236668428893486771168010536327096136366282320926576240041469102400046674516350823297) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-182010285682285441027832738544741081502316588102350539730429146531259103335965103894704374655710645834031521033099534954518156589 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (194211347277613904058593348256573874335580335084319861613459927317006785772698620610277689484195964688678573457916790045475024390793273 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-178780008709858484521602628774919418251743204468065613947254582797841255391132586629745763209095497871748240804285634033725978105747384904755488153441407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanH0) + (((-q11EdgeS003G031082P08AtanDown) * q11EdgeS003G031082P08AtanP6) / (13 : Rat))) = N3.frac (-178780008709858484521602628774919418251743204468065613947254582797841255391132586629745763209095497871748240804285634033725978105747384904755488153441407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-85492352611 : Int) * 274877906944 - (-21373088153 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G031082P08AtanUp - q11EdgeS003G031082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-178780008709858484521602628774919418251743204468065613947254582797841255391132586629745763209095497871748240804285634033725978105747384904755488153441407 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-178780008707763095700105309582292583632459033956068188341356327308216952925718705238829410603896888215466546096401822975437705466706356672412387533952127 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanH0) + (((-q11EdgeS003G031082P08AtanDown) * q11EdgeS003G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P08AtanUp - q11EdgeS003G031082P08AtanDown)) = N3.frac (-178780008707763095700105309582292583632459033956068188341356327308216952925718705238829410603896888215466546096401822975437705466706356672412387533952127) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G031082P08AtanSeries.lo = N3.frac (-178780008709859830406239262639274544303646622525014759518976717134482236668428893486771168010536327096136366282320926576240041469102400046674516350823297) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7102a5f98f6944ac
  have hBridge53 : q11EdgeS003G031082P08AtanSeries.hi = N3.frac (-178780008707763095700105309582292583632459033956068188341356327308216952925718705238829410603896888215466546096401822975437705466706356672412387533952127) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3ee2e1be720900d8
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-178780008709859830406239262639274544303646622525014759518976717134482236668428893486771168010536327096136366282320926576240041469102400046674516350823297 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-178780008709859830406239262639274544303646622525014759518976717134482236668428893486771168010536327096136366282320926576240041469102400046674516350823297 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanH0) - (((-q11EdgeS003G031082P08AtanDown) * q11EdgeS003G031082P08AtanP6) / (13 : Rat))) = q11EdgeS003G031082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-178780008707763095700105309582292583632459033956068188341356327308216952925718705238829410603896888215466546096401822975437705466706356672412387533952127 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-178780008707763095700105309582292583632459033956068188341356327308216952925718705238829410603896888215466546096401822975437705466706356672412387533952127 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G031082P08AtanDown * q11EdgeS003G031082P08AtanH0) + (((-q11EdgeS003G031082P08AtanDown) * q11EdgeS003G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P08AtanUp - q11EdgeS003G031082P08AtanDown)) = q11EdgeS003G031082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_be4c74e43e1ca019 : q11EdgeS003G031082P08AtanShifted.lo = N3.frac (84821676791925413370774689910415465041349179926546959962663205334910441336078030076654416564361594173513243964327724148931276543956459114006068602886545516240116684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aad8f5e634f0e131 : q11EdgeS003G031082P08AtanShifted.hi = N3.frac (16964335358425074714950032613868106443601046419241392319398345004347199383677278472651621992306371735281500907902879684153693623598668898756898631471006927586127818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanShifted_exact : atanS q11EdgeS003G031082P08AtanReduced = q11EdgeS003G031082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082P08AtanReduced q11EdgeS003G031082P08AtanRatio q11EdgeS003G031082P08AtanIndex q11EdgeS003G031082P08AtanSeries q11EdgeS003G031082P08AtanShifted
    q11EdgeS003G031082P08AtanIndex_exact q11EdgeS003G031082P08AtanRatio_exact q11EdgeS003G031082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082P08AtanSeries.lo = N3.frac (-178780008709859830406239262639274544303646622525014759518976717134482236668428893486771168010536327096136366282320926576240041469102400046674516350823297) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7102a5f98f6944ac
  have hBridge9 : q11EdgeS003G031082P08AtanSeries.hi = N3.frac (-178780008707763095700105309582292583632459033956068188341356327308216952925718705238829410603896888215466546096401822975437705466706356672412387533952127) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3ee2e1be720900d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-178780008709859830406239262639274544303646622525014759518976717134482236668428893486771168010536327096136366282320926576240041469102400046674516350823297 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (84821676791925413370774689910415465041349179926546959962663205334910441336078030076654416564361594173513243964327724148931276543956459114006068602886545516240116684367 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G031082P08AtanSeries.lo) = N3.frac (84821676791925413370774689910415465041349179926546959962663205334910441336078030076654416564361594173513243964327724148931276543956459114006068602886545516240116684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-178780008707763095700105309582292583632459033956068188341356327308216952925718705238829410603896888215466546096401822975437705466706356672412387533952127 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (16964335358425074714950032613868106443601046419241392319398345004347199383677278472651621992306371735281500907902879684153693623598668898756898631471006927586127818429 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G031082P08AtanSeries.hi) = N3.frac (16964335358425074714950032613868106443601046419241392319398345004347199383677278472651621992306371735281500907902879684153693623598668898756898631471006927586127818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082P08AtanShifted.lo = N3.frac (84821676791925413370774689910415465041349179926546959962663205334910441336078030076654416564361594173513243964327724148931276543956459114006068602886545516240116684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be4c74e43e1ca019
  have hBridge21 : q11EdgeS003G031082P08AtanShifted.hi = N3.frac (16964335358425074714950032613868106443601046419241392319398345004347199383677278472651621992306371735281500907902879684153693623598668898756898631471006927586127818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aad8f5e634f0e131
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (84821676791925413370774689910415465041349179926546959962663205334910441336078030076654416564361594173513243964327724148931276543956459114006068602886545516240116684367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (84821676791925413370774689910415465041349179926546959962663205334910441336078030076654416564361594173513243964327724148931276543956459114006068602886545516240116684367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G031082P08AtanSeries.lo) = q11EdgeS003G031082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (16964335358425074714950032613868106443601046419241392319398345004347199383677278472651621992306371735281500907902879684153693623598668898756898631471006927586127818429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (16964335358425074714950032613868106443601046419241392319398345004347199383677278472651621992306371735281500907902879684153693623598668898756898631471006927586127818429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G031082P08AtanSeries.hi) = q11EdgeS003G031082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c65e108871ae58f : q11EdgeS003G031082P08AtanPositive.lo = N3.frac (52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c608109fd6d4542 : q11EdgeS003G031082P08AtanPositive.hi = N3.frac (260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P08AtanPositive_exact : atanP q11EdgeS003G031082P08AtanMagnitude = q11EdgeS003G031082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082P08AtanMagnitude q11EdgeS003G031082P08AtanReduced q11EdgeS003G031082P08AtanShifted q11EdgeS003G031082P08AtanPositive
    q11EdgeS003G031082P08AtanReduced_exact q11EdgeS003G031082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P08AtanMagnitude = N3.frac (1378450972103566721471) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (1378450972103566721471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818188291278566721470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082P08AtanShifted.lo = N3.frac (84821676791925413370774689910415465041349179926546959962663205334910441336078030076654416564361594173513243964327724148931276543956459114006068602886545516240116684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be4c74e43e1ca019
  have hBridge24 : q11EdgeS003G031082P08AtanShifted.hi = N3.frac (16964335358425074714950032613868106443601046419241392319398345004347199383677278472651621992306371735281500907902879684153693623598668898756898631471006927586127818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aad8f5e634f0e131
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (16964335358425074714950032613868106443601046419241392319398345004347199383677278472651621992306371735281500907902879684153693623598668898756898631471006927586127818429 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P08AtanShifted.hi) = N3.frac (52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (84821676791925413370774689910415465041349179926546959962663205334910441336078030076654416564361594173513243964327724148931276543956459114006068602886545516240116684367 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P08AtanShifted.lo) = N3.frac (260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082P08AtanPositive.lo = N3.frac (52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c65e108871ae58f
  have hBridge46 : q11EdgeS003G031082P08AtanPositive.hi = N3.frac (260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c608109fd6d4542
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P08AtanShifted.hi) = q11EdgeS003G031082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P08AtanShifted.lo) = q11EdgeS003G031082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082P08AtanValue_exact : atanI q11EdgeS003G031082P08AtanArgument = q11EdgeS003G031082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082P08AtanArgument q11EdgeS003G031082P08AtanMagnitude q11EdgeS003G031082P08AtanPositive q11EdgeS003G031082P08AtanValue
    q11EdgeS003G031082P08AtanMagnitude_exact q11EdgeS003G031082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P08AtanArgument = N3.frac (1378450972103566721471) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (1378450972103566721471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1378450972103566721471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P08AtanPositive.lo = N3.frac (52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c65e108871ae58f
  have hBridge10 : q11EdgeS003G031082P08AtanPositive.hi = N3.frac (260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c608109fd6d4542
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1302643573470 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6213001217970348101971070299979612714842975978351056405050334923378500853853606032228881734536123771112457827960847389514287062509983515853078237375428900630491561984 rfl
  have hInt13 : (52061935086148378145086366237602240176867548650202568340963249930928764024628073418295618442876340794278459534872170402851889470341744383777890728034810200069273768259 : Int) * 1099511627776 < ((1302643573470 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37730487359837111292586444455030754860921275064256326560715516716098021013376500954745864644368562429167043457152828025587417332637997987778747068224571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS003G031082P08AtanPositive.lo) = N3.frac (1302643573470) 1099511627776 := root129_rdn_cert (1302643573470 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1302643573472 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31206133772217339295093704240714607328603219742705435575619496278056510718367582431897319719977951607423376206440851601730905043536233452090579834646193429902197260287 rfl
  have hInt17 : (260309675430941850930505891561381454545857733289548102528538875617534560279592875669068698658232721148960926909020143441103626457873449184045420804521239659627686881713 : Int) * 1099511627776 ≤ (1302643573472 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188511309116819957677693869534337230550218035470331479253209761919326098617782952502976412174545479393974130219127525473777616932203674066068546693353806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS003G031082P08AtanPositive.hi) = N3.frac (1302643573472) 1099511627776 := root129_rup_cert (1302643573472 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082P08AtanValue.lo = N3.frac (651321786735) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G031082P08AtanValue.hi = N3.frac (40707611671) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1302643573470 : Int) * 549755813888 = (651321786735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082P08AtanPositive.lo) = q11EdgeS003G031082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1302643573472 : Int) * 34359738368 = (40707611671 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082P08AtanPositive.hi) = q11EdgeS003G031082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082P08 : EV := ⟨⟨((-445849611903 : Rat) / 1099511627776), ((-445849611887 : Rat) / 1099511627776)⟩, ⟨((300538254301 : Rat) / 2199023255552), ((300538254327 : Rat) / 2199023255552)⟩, ⟨((651321786735 : Rat) / 549755813888), ((40707611671 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G031082P08AtU_exact : edge q11EdgeS003G031082P08U q11EdgeS003G031082Y = q11EdgeS003G031082P08 := by
  refine q11Edge082_exact q11EdgeS003G031082P08U q11EdgeS003G031082Y q11EdgeS003G031082P08LogArgument q11EdgeS003G031082P08AtanArgument q11EdgeS003G031082P08LogValue q11EdgeS003G031082P08AtanValue q11EdgeS003G031082P08
    q11EdgeS003G031082P08LogArgument_exact q11EdgeS003G031082P08AtanArgument_exact q11EdgeS003G031082P08LogValue_exact q11EdgeS003G031082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P08U = N3.frac (1378450972103566721471) (1297885322022877645000) := rfl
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
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (1378450972103566721471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1378450972103566721471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082P08LogValue.lo = N3.frac (300538254301) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G031082P08LogValue.hi = N3.frac (300538254327) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (300538254301 : Int) * (2199023255552 : Int) = (300538254301 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.lo) = N3.frac (300538254301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (300538254327 : Int) * (2199023255552 : Int) = (300538254327 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.hi) = N3.frac (300538254327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082P08AtanValue.lo = N3.frac (651321786735) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G031082P08AtanValue.hi = N3.frac (40707611671) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((300538254301 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1898485001251 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1898485001251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1378450972103566721471 : Int) * (-1898485001251 : Int) * (2854080006167904281131262935040000 : Int) = (-2616968495498482033313433403560221 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2616968495498482033313433403560221) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (651321786735 : Int) * (2229750004818675219633799168 : Int) = (1140347782237125074551171875 : Int) * 259577064404575529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082P08AtanValue.lo) = N3.frac (1140347782237125074551171875) (2229750004818675219633799168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2616968495498482033313433403560221 : Int) * 2229750004818675219633799168 + (1140347782237125074551171875 : Int) * 2854080006167904281131262935040000) * (2854080006167904281131262935040000 : Int) = (-1157323334234961937887933403560221 : Int) * 2854080006167904281131262935040000 * 2229750004818675219633799168 := rfl
  have hBridge57 : ((q11EdgeS003G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P08AtanValue.lo)) = N3.frac (-1157323334234961937887933403560221) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((300538254327 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1898485001225 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1898485001225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (114163200246716171245250517401600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1378450972103566721471 : Int) * (-1898485001225 : Int) * (114163200246716171245250517401600 : Int) = (-104678739818505692321549626752079 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.hi) - (1 : Rat))) = N3.frac (-104678739818505692321549626752079) (114163200246716171245250517401600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (139359375301167201227112448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (40707611671 : Int) * (139359375301167201227112448 : Int) = (71271736389929743464296875 : Int) * 259577064404575529 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082P08AtanValue.hi) = N3.frac (71271736389929743464296875) (139359375301167201227112448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (114163200246716171245250517401600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (139359375301167201227112448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (114163200246716171245250517401600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-104678739818505692321549626752079 : Int) * 139359375301167201227112448 + (71271736389929743464296875 : Int) * 114163200246716171245250517401600) * (114163200246716171245250517401600 : Int) = (-46292933367875246475597626752079 : Int) * 114163200246716171245250517401600 * 139359375301167201227112448 := rfl
  have hBridge77 : ((q11EdgeS003G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P08AtanValue.hi)) = N3.frac (-46292933367875246475597626752079) (114163200246716171245250517401600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2854080006167904281131262935040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-445849611903 : Int) * 2854080006167904281131262935040000 ≤ (-1157323334234961937887933403560221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2241262020660721370650194428821504 rfl
  have hInt80 : (-1157323334234961937887933403560221 : Int) * 1099511627776 < ((-445849611903 : Int)+1) * 2854080006167904281131262935040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612817985507182910481068506218495 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P08AtanValue.lo))) = N3.frac (-445849611903) 1099511627776 := root129_rdn_cert (-445849611903 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (114163200246716171245250517401600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-445849611887 : Int)-1) * 114163200246716171245250517401600 < (-46292933367875246475597626752079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52012717306735194253684948074495 rfl
  have hInt84 : (-46292933367875246475597626752079 : Int) * 1099511627776 ≤ (-445849611887 : Int) * 114163200246716171245250517401600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62150482939980976991565569327104 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P08AtanValue.hi))) = N3.frac (-445849611887) 1099511627776 := root129_rup_cert (-445849611887 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082P08.g.lo = N3.frac (-445849611903) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-445849611903 : Int) * 1099511627776 = (-445849611903 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P08AtanValue.lo))) = q11EdgeS003G031082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082P08.g.hi = N3.frac (-445849611887) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-445849611887 : Int) * 1099511627776 = (-445849611887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P08AtanValue.hi))) = q11EdgeS003G031082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082P08.l.lo = N3.frac (300538254301) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (300538254301 : Int) * 2199023255552 = (300538254301 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.lo) = q11EdgeS003G031082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082P08.l.hi = N3.frac (300538254327) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (300538254327 : Int) * 2199023255552 = (300538254327 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P08LogValue.hi) = q11EdgeS003G031082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082P08.a.lo = N3.frac (651321786735) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (651321786735 : Int) * 549755813888 = (651321786735 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G031082P08AtanValue.lo = q11EdgeS003G031082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082P08.a.hi = N3.frac (40707611671) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (40707611671 : Int) * 34359738368 = (40707611671 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G031082P08AtanValue.hi = q11EdgeS003G031082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082P08_exact : edge (q11EdgeS003G031082X - pinnedEdge 8) q11EdgeS003G031082Y = q11EdgeS003G031082P08 := by
  rw [q11EdgeS003G031082P08U_exact]
  exact q11EdgeS003G031082P08AtU_exact

end Li2Lean.P0.Q11Data
end
