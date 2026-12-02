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
def q11EdgeS003G031082P04U : Rat := ((2027393633115005543971 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082P04LogArgument : Rat := ((4424219215120477526906865148430065614448841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082P04AtanArgument : Rat := ((2027393633115005543971 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082P04U_exact : q11EdgeS003G031082X - pinnedEdge 4 = q11EdgeS003G031082P04U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 32 - (24 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (2027393633115005543971 : Int) * 1297885322022877645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G031082X - pinnedEdge 4) = N3.frac (2027393633115005543971) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082P04U = N3.frac (2027393633115005543971) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2027393633115005543971 : Int) * 1297885322022877645000 = (2027393633115005543971 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X - pinnedEdge 4) = q11EdgeS003G031082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082P04LogArgument_exact : q11EdgeS003G031082P04U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082P04LogArgument := by
  have hBridge1 : q11EdgeS003G031082P04U = N3.frac (2027393633115005543971) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2027393633115005543971 : Int) * (2027393633115005543971 : Int) * (1684506309122428803295376766640746025000000 : Int) = (4110324943595261704226240148430065614448841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082P04U * q11EdgeS003G031082P04U) = N3.frac (4110324943595261704226240148430065614448841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04U ^ 2) = (q11EdgeS003G031082P04U * q11EdgeS003G031082P04U) := pow_two q11EdgeS003G031082P04U
  have hBridge8 : (q11EdgeS003G031082P04U ^ 2) = N3.frac (4110324943595261704226240148430065614448841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4110324943595261704226240148430065614448841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (4424219215120477526906865148430065614448841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082P04U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (4424219215120477526906865148430065614448841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082P04LogArgument = N3.frac (4424219215120477526906865148430065614448841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4424219215120477526906865148430065614448841 : Int) * 1684506309122428803295376766640746025000000 = (4424219215120477526906865148430065614448841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082P04U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082P04AtanArgument_exact : q11EdgeS003G031082P04U / q11EdgeS003G031082Y = q11EdgeS003G031082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G031082P04U = N3.frac (2027393633115005543971) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2027393633115005543971 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (2027393633115005543971 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082P04U / q11EdgeS003G031082Y) = N3.frac (2027393633115005543971) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082P04AtanArgument = N3.frac (2027393633115005543971) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2027393633115005543971 : Int) * 560262680825000000000 = (2027393633115005543971 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082P04U / q11EdgeS003G031082Y) = q11EdgeS003G031082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082P04LogK : Int := 1
def q11EdgeS003G031082P04LogDown : Rat := ((360972265621 : Rat) / 274877906944)
def q11EdgeS003G031082P04LogUp : Rat := ((1443889062485 : Rat) / 1099511627776)
def q11EdgeS003G031082P04LogY : Rat := ((86094358677 : Rat) / 635850172565)
theorem q11EdgeS003G031082P04LogK_exact : logRed q11EdgeS003G031082P04LogArgument = q11EdgeS003G031082P04LogK := by
  have hBridge1 : q11EdgeS003G031082P04LogArgument = N3.frac (4424219215120477526906865148430065614448841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-320637770246110153628719272346277313247239 : Int) * 4424219215120477526906865148430065614448841 + (842129101288586867614986144464530996100278 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082P04LogArgument.num = (4424219215120477526906865148430065614448841 : Int) ∧ q11EdgeS003G031082P04LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (-320637770246110153628719272346277313247239) (842129101288586867614986144464530996100278) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4424219215120477526906865148430065614448841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4424219215120477526906865148430065614448841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4424219215120477526906865148430065614448841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1684506309122428803295376766640746025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1684506309122428803295376766640746025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1684506309122428803295376766640746025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3369012618244857606590753533281492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4424219215120477526906865148430065614448841 : Int) * 1 * (3369012618244857606590753533281492050000000 : Int) = (4424219215120477526906865148430065614448841 : Int) * 1684506309122428803295376766640746025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082P04LogArgument / pow2z (1 : Int)) = N3.frac (4424219215120477526906865148430065614448841) (3369012618244857606590753533281492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3369012618244857606590753533281492050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3369012618244857606590753533281492049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4424219215120477526906865148430065614448841 : Int) * 3 ≤ (4 : Int) * 3369012618244857606590753533281492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203392827617997845642418687835771356653477 rfl
  have hBridge42 : (q11EdgeS003G031082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3369012618244857606590753533281492050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3369012618244857606590753533281492049999999 rfl
  have hInt45 : (2 : Int) * 3369012618244857606590753533281492050000000 ≤ (4424219215120477526906865148430065614448841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6534632408871717367539088378727212743346523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G031082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4424219215120477526906865148430065614448841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G031082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G031082P04LogDown_exact : rdn (q11EdgeS003G031082P04LogArgument / pow2z q11EdgeS003G031082P04LogK) = q11EdgeS003G031082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P04LogArgument = N3.frac (4424219215120477526906865148430065614448841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3369012618244857606590753533281492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4424219215120477526906865148430065614448841 : Int) * 1 * (3369012618244857606590753533281492050000000 : Int) = (4424219215120477526906865148430065614448841 : Int) * 1684506309122428803295376766640746025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P04LogArgument / pow2z q11EdgeS003G031082P04LogK) = N3.frac (4424219215120477526906865148430065614448841) (3369012618244857606590753533281492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3369012618244857606590753533281492050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1443889062484 : Int) * 3369012618244857606590753533281492050000000 ≤ (4424219215120477526906865148430065614448841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 639714425394919066741246497931540786607616 rfl
  have hInt18 : (4424219215120477526906865148430065614448841 : Int) * 1099511627776 < ((1443889062484 : Int)+1) * 3369012618244857606590753533281492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2729298192849938539849507035349951263392383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082P04LogArgument / pow2z q11EdgeS003G031082P04LogK)) = N3.frac (1443889062484) 1099511627776 := root129_rdn_cert (1443889062484 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P04LogDown = N3.frac (360972265621) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1443889062484 : Int) * 274877906944 = (360972265621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082P04LogArgument / pow2z q11EdgeS003G031082P04LogK)) = q11EdgeS003G031082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P04LogUp_exact : rup (q11EdgeS003G031082P04LogArgument / pow2z q11EdgeS003G031082P04LogK) = q11EdgeS003G031082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P04LogArgument = N3.frac (4424219215120477526906865148430065614448841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3369012618244857606590753533281492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4424219215120477526906865148430065614448841 : Int) * 1 * (3369012618244857606590753533281492050000000 : Int) = (4424219215120477526906865148430065614448841 : Int) * 1684506309122428803295376766640746025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P04LogArgument / pow2z q11EdgeS003G031082P04LogK) = N3.frac (4424219215120477526906865148430065614448841) (3369012618244857606590753533281492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3369012618244857606590753533281492050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1443889062485 : Int)-1) * 3369012618244857606590753533281492050000000 < (4424219215120477526906865148430065614448841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639714425394919066741246497931540786607615 rfl
  have hInt18 : (4424219215120477526906865148430065614448841 : Int) * 1099511627776 ≤ (1443889062485 : Int) * 3369012618244857606590753533281492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2729298192849938539849507035349951263392384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082P04LogArgument / pow2z q11EdgeS003G031082P04LogK)) = N3.frac (1443889062485) 1099511627776 := root129_rup_cert (1443889062485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P04LogUp = N3.frac (1443889062485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1443889062485 : Int) * 1099511627776 = (1443889062485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082P04LogArgument / pow2z q11EdgeS003G031082P04LogK)) = q11EdgeS003G031082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P04LogY_exact : logCoordinate q11EdgeS003G031082P04LogDown = q11EdgeS003G031082P04LogY := by
  have hBridge1 : q11EdgeS003G031082P04LogDown = N3.frac (360972265621) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((360972265621 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (86094358677 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082P04LogDown - (1 : Rat)) = N3.frac (86094358677) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((360972265621 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (635850172565 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082P04LogDown + (1 : Rat)) = N3.frac (635850172565) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86094358677 : Int) * 274877906944 * (635850172565 : Int) = (86094358677 : Int) * 274877906944 * (635850172565 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082P04LogDown - (1 : Rat)) / (q11EdgeS003G031082P04LogDown + (1 : Rat))) = N3.frac (86094358677) (635850172565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082P04LogDown = ((q11EdgeS003G031082P04LogDown - (1 : Rat)) / (q11EdgeS003G031082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082P04LogDown = N3.frac (86094358677) (635850172565) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt23 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86094358677 : Int) * 635850172565 = (86094358677 : Int) * 635850172565 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082P04LogDown = q11EdgeS003G031082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082P04LogH0 : Rat := ((836977911044987372217827760997850792813106895141607576380641829309339720850426703019111921785285690935271147135033521468 : Rat) / 831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125)
def q11EdgeS003G031082P04LogH1 : Rat := ((2080381484665923819689460795094085912966168233740104956537041846338549488952636284303445858404301 : Rat) / 6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375)
def q11EdgeS003G031082P04LogH2 : Rat := ((1031290397710949532036684840451337099800782346595976948517993753397652448 : Rat) / 5088848082947093435190040014988046026863832334986362416227438586582703125)
def q11EdgeS003G031082P04LogH3 : Rat := ((1824115744037185739453679892423016941150646010887 : Rat) / 12586642560118175731984442867454852093504388248125)
def q11EdgeS003G031082P04LogH4 : Rat := ((4514070008824378392184436 : Rat) / 40026238753143087589243275)
def q11EdgeS003G031082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P04LogP1 : Rat := ((7412238596003925190329 : Rat) / 404305441950940278679225)
def q11EdgeS003G031082P04LogP2 : Rat := ((54941281004090240110506534883287118875128241 : Rat) / 163462890391145139376421335940972105110446600625)
def q11EdgeS003G031082P04LogP3 : Rat := ((407237883572414966598863969392046186017880832132528562730207981289 : Rat) / 66088936142170044612857662532312286063166653701121589821135566059515625)
def q11EdgeS003G031082P04LogP4 : Rat := ((3018544358370407062554351234879556114291376061760203920604615807578316512448314195754081 : Rat) / 26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625)
def q11EdgeS003G031082P04LogP5 : Rat := ((22374170996863035254419481602916238879202343276069092525141776203829932068074175869787861643703803331603482649 : Rat) / 10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625)
def q11EdgeS003G031082P04LogP6 : Rat := ((165842693816539807718133040186765925379276350763566109614612338529138078184346661355047790132548067924310176871511848774156574101521 : Rat) / 4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625)
theorem q11EdgeS003G031082P04LogH6_exact : hsum (q11EdgeS003G031082P04LogY ^ 2) 6 0 = q11EdgeS003G031082P04LogH6 := by
  have hBridge1 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt2 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge6 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge8 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082P04LogH5_exact : hsum (q11EdgeS003G031082P04LogY ^ 2) 5 1 = q11EdgeS003G031082P04LogH5 := by
  have hBridge1 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt2 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge6 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge8 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7412238596003925190329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 404305441950940278679225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH6)) = q11EdgeS003G031082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 5 0 q11EdgeS003G031082P04LogH6 q11EdgeS003G031082P04LogH5 q11EdgeS003G031082P04LogH6_exact hBridge32
theorem q11EdgeS003G031082P04LogH4_exact : hsum (q11EdgeS003G031082P04LogY ^ 2) 4 2 = q11EdgeS003G031082P04LogH4 := by
  have hBridge1 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt2 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge6 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge8 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P04LogH4 = N3.frac (4514070008824378392184436) (40026238753143087589243275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4447359861460343065471475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7412238596003925190329 : Int) * (1 : Int) * (4447359861460343065471475 : Int) = (7412238596003925190329 : Int) * 404305441950940278679225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH5) = N3.frac (7412238596003925190329) (4447359861460343065471475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4447359861460343065471475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40026238753143087589243275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4447359861460343065471475 + (7412238596003925190329 : Int) * 9) * (40026238753143087589243275 : Int) = (4514070008824378392184436 : Int) * 9 * 4447359861460343065471475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH5)) = N3.frac (4514070008824378392184436) (40026238753143087589243275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40026238753143087589243275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40026238753143087589243275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4514070008824378392184436 : Int) * 40026238753143087589243275 = (4514070008824378392184436 : Int) * 40026238753143087589243275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH5)) = q11EdgeS003G031082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 4 1 q11EdgeS003G031082P04LogH5 q11EdgeS003G031082P04LogH4 q11EdgeS003G031082P04LogH5_exact hBridge32
theorem q11EdgeS003G031082P04LogH3_exact : hsum (q11EdgeS003G031082P04LogY ^ 2) 3 3 = q11EdgeS003G031082P04LogH3 := by
  have hBridge1 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt2 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge6 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge8 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P04LogH3 = N3.frac (1824115744037185739453679892423016941150646010887) (12586642560118175731984442867454852093504388248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P04LogH4 = N3.frac (4514070008824378392184436) (40026238753143087589243275) := rfl
  have hInt19 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40026238753143087589243275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1798091794302596533140634695350693156214912606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7412238596003925190329 : Int) * (4514070008824378392184436 : Int) * (1798091794302596533140634695350693156214912606875 : Int) = (3717707104941315187577885296046254990819057716 : Int) * 404305441950940278679225 * 40026238753143087589243275 := rfl
  have hBridge23 : ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH4) = N3.frac (3717707104941315187577885296046254990819057716) (1798091794302596533140634695350693156214912606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1798091794302596533140634695350693156214912606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12586642560118175731984442867454852093504388248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1798091794302596533140634695350693156214912606875 + (3717707104941315187577885296046254990819057716 : Int) * 7) * (12586642560118175731984442867454852093504388248125 : Int) = (1824115744037185739453679892423016941150646010887 : Int) * 7 * 1798091794302596533140634695350693156214912606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH4)) = N3.frac (1824115744037185739453679892423016941150646010887) (12586642560118175731984442867454852093504388248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12586642560118175731984442867454852093504388248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12586642560118175731984442867454852093504388248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1824115744037185739453679892423016941150646010887 : Int) * 12586642560118175731984442867454852093504388248125 = (1824115744037185739453679892423016941150646010887 : Int) * 12586642560118175731984442867454852093504388248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH4)) = q11EdgeS003G031082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 3 2 q11EdgeS003G031082P04LogH4 q11EdgeS003G031082P04LogH3 q11EdgeS003G031082P04LogH4_exact hBridge32
theorem q11EdgeS003G031082P04LogH2_exact : hsum (q11EdgeS003G031082P04LogY ^ 2) 2 4 = q11EdgeS003G031082P04LogH2 := by
  have hBridge1 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt2 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge6 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge8 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P04LogH2 = N3.frac (1031290397710949532036684840451337099800782346595976948517993753397652448) (5088848082947093435190040014988046026863832334986362416227438586582703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P04LogH3 = N3.frac (1824115744037185739453679892423016941150646010887) (12586642560118175731984442867454852093504388248125) := rfl
  have hInt19 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12586642560118175731984442867454852093504388248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5088848082947093435190040014988046026863832334986362416227438586582703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7412238596003925190329 : Int) * (1824115744037185739453679892423016941150646010887 : Int) * (5088848082947093435190040014988046026863832334986362416227438586582703125 : Int) = (13520781121530844998676837453727894428015879598704465272506036081111823 : Int) * 404305441950940278679225 * 12586642560118175731984442867454852093504388248125 := rfl
  have hBridge23 : ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH3) = N3.frac (13520781121530844998676837453727894428015879598704465272506036081111823) (5088848082947093435190040014988046026863832334986362416227438586582703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5088848082947093435190040014988046026863832334986362416227438586582703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5088848082947093435190040014988046026863832334986362416227438586582703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5088848082947093435190040014988046026863832334986362416227438586582703125 + (13520781121530844998676837453727894428015879598704465272506036081111823 : Int) * 5) * (5088848082947093435190040014988046026863832334986362416227438586582703125 : Int) = (1031290397710949532036684840451337099800782346595976948517993753397652448 : Int) * 5 * 5088848082947093435190040014988046026863832334986362416227438586582703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH3)) = N3.frac (1031290397710949532036684840451337099800782346595976948517993753397652448) (5088848082947093435190040014988046026863832334986362416227438586582703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5088848082947093435190040014988046026863832334986362416227438586582703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5088848082947093435190040014988046026863832334986362416227438586582703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1031290397710949532036684840451337099800782346595976948517993753397652448 : Int) * 5088848082947093435190040014988046026863832334986362416227438586582703125 = (1031290397710949532036684840451337099800782346595976948517993753397652448 : Int) * 5088848082947093435190040014988046026863832334986362416227438586582703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH3)) = q11EdgeS003G031082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 2 3 q11EdgeS003G031082P04LogH3 q11EdgeS003G031082P04LogH2 q11EdgeS003G031082P04LogH3_exact hBridge32
theorem q11EdgeS003G031082P04LogH1_exact : hsum (q11EdgeS003G031082P04LogY ^ 2) 1 5 = q11EdgeS003G031082P04LogH1 := by
  have hBridge1 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt2 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge6 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge8 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P04LogH1 = N3.frac (2080381484665923819689460795094085912966168233740104956537041846338549488952636284303445858404301) (6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P04LogH2 = N3.frac (1031290397710949532036684840451337099800782346595976948517993753397652448) (5088848082947093435190040014988046026863832334986362416227438586582703125) := rfl
  have hInt19 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5088848082947093435190040014988046026863832334986362416227438586582703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2057448973197119805136662976758719731820291163789664737052567234075920642840167878650605280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7412238596003925190329 : Int) * (1031290397710949532036684840451337099800782346595976948517993753397652448 : Int) * (2057448973197119805136662976758719731820291163789664737052567234075920642840167878650605280078125 : Int) = (7644170489601338184265939445122060381959023316813406494824870754209615370822801884280192775392 : Int) * 404305441950940278679225 * 5088848082947093435190040014988046026863832334986362416227438586582703125 := rfl
  have hBridge23 : ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH2) = N3.frac (7644170489601338184265939445122060381959023316813406494824870754209615370822801884280192775392) (2057448973197119805136662976758719731820291163789664737052567234075920642840167878650605280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2057448973197119805136662976758719731820291163789664737052567234075920642840167878650605280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2057448973197119805136662976758719731820291163789664737052567234075920642840167878650605280078125 + (7644170489601338184265939445122060381959023316813406494824870754209615370822801884280192775392 : Int) * 3) * (6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375 : Int) = (2080381484665923819689460795094085912966168233740104956537041846338549488952636284303445858404301 : Int) * 3 * 2057448973197119805136662976758719731820291163789664737052567234075920642840167878650605280078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH2)) = N3.frac (2080381484665923819689460795094085912966168233740104956537041846338549488952636284303445858404301) (6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2080381484665923819689460795094085912966168233740104956537041846338549488952636284303445858404301 : Int) * 6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375 = (2080381484665923819689460795094085912966168233740104956537041846338549488952636284303445858404301 : Int) * 6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH2)) = q11EdgeS003G031082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 1 4 q11EdgeS003G031082P04LogH2 q11EdgeS003G031082P04LogH1 q11EdgeS003G031082P04LogH2_exact hBridge32
theorem q11EdgeS003G031082P04LogH0_exact : hsum (q11EdgeS003G031082P04LogY ^ 2) 0 6 = q11EdgeS003G031082P04LogH0 := by
  have hBridge1 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt2 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge6 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge8 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P04LogH0 = N3.frac (836977911044987372217827760997850792813106895141607576380641829309339720850426703019111921785285690935271147135033521468) (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P04LogH1 = N3.frac (2080381484665923819689460795094085912966168233740104956537041846338549488952636284303445858404301) (6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375) := rfl
  have hInt19 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7412238596003925190329 : Int) * (2080381484665923819689460795094085912966168233740104956537041846338549488952636284303445858404301 : Int) * (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 : Int) = (5140094645017569531860735795266042288907952327009408443730009249524180655552107553659318382580971074928726555219068343 : Int) * 404305441950940278679225 * 6172346919591359415409988930276159195460873491368994211157701702227761928520503635951815840234375 := rfl
  have hBridge23 : ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH1) = N3.frac (5140094645017569531860735795266042288907952327009408443730009249524180655552107553659318382580971074928726555219068343) (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 + (5140094645017569531860735795266042288907952327009408443730009249524180655552107553659318382580971074928726555219068343 : Int) * 1) * (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 : Int) = (836977911044987372217827760997850792813106895141607576380641829309339720850426703019111921785285690935271147135033521468 : Int) * 1 * 831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH1)) = N3.frac (836977911044987372217827760997850792813106895141607576380641829309339720850426703019111921785285690935271147135033521468) (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (836977911044987372217827760997850792813106895141607576380641829309339720850426703019111921785285690935271147135033521468 : Int) * 831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 = (836977911044987372217827760997850792813106895141607576380641829309339720850426703019111921785285690935271147135033521468 : Int) * 831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P04LogY ^ 2) * q11EdgeS003G031082P04LogH1)) = q11EdgeS003G031082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 0 5 q11EdgeS003G031082P04LogH1 q11EdgeS003G031082P04LogH0 q11EdgeS003G031082P04LogH1_exact hBridge32
theorem q11EdgeS003G031082P04LogP0_exact : (q11EdgeS003G031082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P04LogP0 := by
  have hBridge1 : q11EdgeS003G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082P04LogP1_exact : (q11EdgeS003G031082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P04LogP1 := by
  have hBridge1 : q11EdgeS003G031082P04LogP1 = N3.frac (7412238596003925190329) (404305441950940278679225) := rfl
  have hBridge2 : q11EdgeS003G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt4 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge8 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge10 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7412238596003925190329 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 1 * 404305441950940278679225 := rfl
  have hBridge15 : (q11EdgeS003G031082P04LogP0 * (q11EdgeS003G031082P04LogY ^ 2)) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7412238596003925190329 : Int) * 404305441950940278679225 = (7412238596003925190329 : Int) * 404305441950940278679225 := rfl
  have hBridge19 : (q11EdgeS003G031082P04LogP0 * (q11EdgeS003G031082P04LogY ^ 2)) = q11EdgeS003G031082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 0 q11EdgeS003G031082P04LogP0 q11EdgeS003G031082P04LogP1 q11EdgeS003G031082P04LogP0_exact hBridge19
theorem q11EdgeS003G031082P04LogP2_exact : (q11EdgeS003G031082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P04LogP2 := by
  have hBridge1 : q11EdgeS003G031082P04LogP2 = N3.frac (54941281004090240110506534883287118875128241) (163462890391145139376421335940972105110446600625) := rfl
  have hBridge2 : q11EdgeS003G031082P04LogP1 = N3.frac (7412238596003925190329) (404305441950940278679225) := rfl
  have hBridge3 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt4 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge8 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge10 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge9.trans hBridge8
  have hInt11 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163462890391145139376421335940972105110446600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7412238596003925190329 : Int) * (7412238596003925190329 : Int) * (163462890391145139376421335940972105110446600625 : Int) = (54941281004090240110506534883287118875128241 : Int) * 404305441950940278679225 * 404305441950940278679225 := rfl
  have hBridge15 : (q11EdgeS003G031082P04LogP1 * (q11EdgeS003G031082P04LogY ^ 2)) = N3.frac (54941281004090240110506534883287118875128241) (163462890391145139376421335940972105110446600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163462890391145139376421335940972105110446600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163462890391145139376421335940972105110446600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54941281004090240110506534883287118875128241 : Int) * 163462890391145139376421335940972105110446600625 = (54941281004090240110506534883287118875128241 : Int) * 163462890391145139376421335940972105110446600625 := rfl
  have hBridge19 : (q11EdgeS003G031082P04LogP1 * (q11EdgeS003G031082P04LogY ^ 2)) = q11EdgeS003G031082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 1 q11EdgeS003G031082P04LogP1 q11EdgeS003G031082P04LogP2 q11EdgeS003G031082P04LogP1_exact hBridge19
theorem q11EdgeS003G031082P04LogP3_exact : (q11EdgeS003G031082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P04LogP3 := by
  have hBridge1 : q11EdgeS003G031082P04LogP3 = N3.frac (407237883572414966598863969392046186017880832132528562730207981289) (66088936142170044612857662532312286063166653701121589821135566059515625) := rfl
  have hBridge2 : q11EdgeS003G031082P04LogP2 = N3.frac (54941281004090240110506534883287118875128241) (163462890391145139376421335940972105110446600625) := rfl
  have hBridge3 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt4 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge8 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge10 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge9.trans hBridge8
  have hInt11 : (163462890391145139376421335940972105110446600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66088936142170044612857662532312286063166653701121589821135566059515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54941281004090240110506534883287118875128241 : Int) * (7412238596003925190329 : Int) * (66088936142170044612857662532312286063166653701121589821135566059515625 : Int) = (407237883572414966598863969392046186017880832132528562730207981289 : Int) * 163462890391145139376421335940972105110446600625 * 404305441950940278679225 := rfl
  have hBridge15 : (q11EdgeS003G031082P04LogP2 * (q11EdgeS003G031082P04LogY ^ 2)) = N3.frac (407237883572414966598863969392046186017880832132528562730207981289) (66088936142170044612857662532312286063166653701121589821135566059515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66088936142170044612857662532312286063166653701121589821135566059515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (66088936142170044612857662532312286063166653701121589821135566059515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (407237883572414966598863969392046186017880832132528562730207981289 : Int) * 66088936142170044612857662532312286063166653701121589821135566059515625 = (407237883572414966598863969392046186017880832132528562730207981289 : Int) * 66088936142170044612857662532312286063166653701121589821135566059515625 := rfl
  have hBridge19 : (q11EdgeS003G031082P04LogP2 * (q11EdgeS003G031082P04LogY ^ 2)) = q11EdgeS003G031082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 2 q11EdgeS003G031082P04LogP2 q11EdgeS003G031082P04LogP3 q11EdgeS003G031082P04LogP2_exact hBridge19
theorem q11EdgeS003G031082P04LogP4_exact : (q11EdgeS003G031082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P04LogP4 := by
  have hBridge1 : q11EdgeS003G031082P04LogP4 = N3.frac (3018544358370407062554351234879556114291376061760203920604615807578316512448314195754081) (26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625) := rfl
  have hBridge2 : q11EdgeS003G031082P04LogP3 = N3.frac (407237883572414966598863969392046186017880832132528562730207981289) (66088936142170044612857662532312286063166653701121589821135566059515625) := rfl
  have hBridge3 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt4 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge8 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge10 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge9.trans hBridge8
  have hInt11 : (66088936142170044612857662532312286063166653701121589821135566059515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (407237883572414966598863969392046186017880832132528562730207981289 : Int) * (7412238596003925190329 : Int) * (26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625 : Int) = (3018544358370407062554351234879556114291376061760203920604615807578316512448314195754081 : Int) * 66088936142170044612857662532312286063166653701121589821135566059515625 * 404305441950940278679225 := rfl
  have hBridge15 : (q11EdgeS003G031082P04LogP3 * (q11EdgeS003G031082P04LogY ^ 2)) = N3.frac (3018544358370407062554351234879556114291376061760203920604615807578316512448314195754081) (26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3018544358370407062554351234879556114291376061760203920604615807578316512448314195754081 : Int) * 26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625 = (3018544358370407062554351234879556114291376061760203920604615807578316512448314195754081 : Int) * 26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625 := rfl
  have hBridge19 : (q11EdgeS003G031082P04LogP3 * (q11EdgeS003G031082P04LogY ^ 2)) = q11EdgeS003G031082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 3 q11EdgeS003G031082P04LogP3 q11EdgeS003G031082P04LogP4 q11EdgeS003G031082P04LogP3_exact hBridge19
theorem q11EdgeS003G031082P04LogP5_exact : (q11EdgeS003G031082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P04LogP5 := by
  have hBridge1 : q11EdgeS003G031082P04LogP5 = N3.frac (22374170996863035254419481602916238879202343276069092525141776203829932068074175869787861643703803331603482649) (10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625) := rfl
  have hBridge2 : q11EdgeS003G031082P04LogP4 = N3.frac (3018544358370407062554351234879556114291376061760203920604615807578316512448314195754081) (26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625) := rfl
  have hBridge3 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt4 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge8 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge10 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge9.trans hBridge8
  have hInt11 : (26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3018544358370407062554351234879556114291376061760203920604615807578316512448314195754081 : Int) * (7412238596003925190329 : Int) * (10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625 : Int) = (22374170996863035254419481602916238879202343276069092525141776203829932068074175869787861643703803331603482649 : Int) * 26720116535027529936839778918944412101562222906359282299383990052934034322599582839618250390625 * 404305441950940278679225 := rfl
  have hBridge15 : (q11EdgeS003G031082P04LogP4 * (q11EdgeS003G031082P04LogY ^ 2)) = N3.frac (22374170996863035254419481602916238879202343276069092525141776203829932068074175869787861643703803331603482649) (10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22374170996863035254419481602916238879202343276069092525141776203829932068074175869787861643703803331603482649 : Int) * 10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625 = (22374170996863035254419481602916238879202343276069092525141776203829932068074175869787861643703803331603482649 : Int) * 10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625 := rfl
  have hBridge19 : (q11EdgeS003G031082P04LogP4 * (q11EdgeS003G031082P04LogY ^ 2)) = q11EdgeS003G031082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 4 q11EdgeS003G031082P04LogP4 q11EdgeS003G031082P04LogP5 q11EdgeS003G031082P04LogP4_exact hBridge19
theorem q11EdgeS003G031082P04LogP6_exact : (q11EdgeS003G031082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P04LogP6 := by
  have hBridge1 : q11EdgeS003G031082P04LogP6 = N3.frac (165842693816539807718133040186765925379276350763566109614612338529138078184346661355047790132548067924310176871511848774156574101521) (4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625) := rfl
  have hBridge2 : q11EdgeS003G031082P04LogP5 = N3.frac (22374170996863035254419481602916238879202343276069092525141776203829932068074175869787861643703803331603482649) (10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625) := rfl
  have hBridge3 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hInt4 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge8 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge10 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge9.trans hBridge8
  have hInt11 : (10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22374170996863035254419481602916238879202343276069092525141776203829932068074175869787861643703803331603482649 : Int) * (7412238596003925190329 : Int) * (4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625 : Int) = (165842693816539807718133040186765925379276350763566109614612338529138078184346661355047790132548067924310176871511848774156574101521 : Int) * 10803088524674932502415156171462139617197388867722054129050802857919682340193176564486397446788372985199252215322265625 * 404305441950940278679225 := rfl
  have hBridge15 : (q11EdgeS003G031082P04LogP5 * (q11EdgeS003G031082P04LogY ^ 2)) = N3.frac (165842693816539807718133040186765925379276350763566109614612338529138078184346661355047790132548067924310176871511848774156574101521) (4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165842693816539807718133040186765925379276350763566109614612338529138078184346661355047790132548067924310176871511848774156574101521 : Int) * 4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625 = (165842693816539807718133040186765925379276350763566109614612338529138078184346661355047790132548067924310176871511848774156574101521 : Int) * 4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625 := rfl
  have hBridge19 : (q11EdgeS003G031082P04LogP5 * (q11EdgeS003G031082P04LogY ^ 2)) = q11EdgeS003G031082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04LogY ^ 2) 5 q11EdgeS003G031082P04LogP5 q11EdgeS003G031082P04LogP6 q11EdgeS003G031082P04LogP5_exact hBridge19
def q11EdgeS003G031082P04LogPositive : QI := ⟨((1061711830955 : Rat) / 1099511627776), ((265427957745 : Rat) / 274877906944)⟩
theorem q11EdgeS003G031082P04LogPositive_exact : logPos q11EdgeS003G031082P04LogArgument q11EdgeS003G031082P04LogK = q11EdgeS003G031082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082P04LogArgument q11EdgeS003G031082P04LogK q11EdgeS003G031082P04LogDown q11EdgeS003G031082P04LogUp q11EdgeS003G031082P04LogY q11EdgeS003G031082P04LogH0 q11EdgeS003G031082P04LogP6 q11EdgeS003G031082P04LogPositive
    q11EdgeS003G031082P04LogDown_exact q11EdgeS003G031082P04LogUp_exact q11EdgeS003G031082P04LogY_exact q11EdgeS003G031082P04LogH0_exact q11EdgeS003G031082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P04LogDown = N3.frac (360972265621) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G031082P04LogUp = N3.frac (1443889062485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P04LogY = N3.frac (86094358677) (635850172565) := rfl
  have hBridge7 : q11EdgeS003G031082P04LogH0 = N3.frac (836977911044987372217827760997850792813106895141607576380641829309339720850426703019111921785285690935271147135033521468) (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125) := rfl
  have hBridge8 : q11EdgeS003G031082P04LogP6 = N3.frac (165842693816539807718133040186765925379276350763566109614612338529138078184346661355047790132548067924310176871511848774156574101521) (4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (360972265621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360972265620 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (635850172565 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 635850172564 rfl
  have hInt15 : (0 : Int) * 635850172565 ≤ (86094358677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86094358677 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G031082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86094358677 : Int) * (836977911044987372217827760997850792813106895141607576380641829309339720850426703019111921785285690935271147135033521468 : Int) * (528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 : Int) = (72059076478233342706657368229156797582580438857063391387295651132027705112939692038225980580189156456297001731692816949684371577836 : Int) * 635850172565 * 831837816399969802685967025202584750524198942814598167936911820059815540194874595465452603402704719860342420579814453125 := rfl
  have hBridge21 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0) = N3.frac (72059076478233342706657368229156797582580438857063391387295651132027705112939692038225980580189156456297001731692816949684371577836) (528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (72059076478233342706657368229156797582580438857063391387295651132027705112939692038225980580189156456297001731692816949684371577836 : Int) * (528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 : Int) = (144118152956466685413314736458313595165160877714126782774591302264055410225879384076451961160378312912594003463385633899368743155672 : Int) * 1 * 528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) = N3.frac (144118152956466685413314736458313595165160877714126782774591302264055410225879384076451961160378312912594003463385633899368743155672) (528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2777232989135119248215231198469265839910151051520964455968263654324402863590618474781446187264303028527600343643970430529750251900666287671900333251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86094358677 : Int) * (165842693816539807718133040186765925379276350763566109614612338529138078184346661355047790132548067924310176871511848774156574101521 : Int) * (2777232989135119248215231198469265839910151051520964455968263654324402863590618474781446187264303028527600343643970430529750251900666287671900333251953125 : Int) = (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717 : Int) * 635850172565 * 4367747480403829979284911257637107282791118654826726092308367594764408072769583073521023991678537240734169059293994988537398843979609619140625 := rfl
  have hBridge31 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) = N3.frac (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717) (2777232989135119248215231198469265839910151051520964455968263654324402863590618474781446187264303028527600343643970430529750251900666287671900333251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (635850172565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (86094358677 : Int) * (86094358677 : Int) * (404305441950940278679225 : Int) = (7412238596003925190329 : Int) * 635850172565 * 635850172565 := rfl
  have hBridge36 : (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) = N3.frac (7412238596003925190329) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G031082P04LogY ^ 2) = (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogY) := pow_two q11EdgeS003G031082P04LogY
  have hBridge38 : (q11EdgeS003G031082P04LogY ^ 2) = N3.frac (7412238596003925190329) (404305441950940278679225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 404305441950940278679225 - (7412238596003925190329 : Int) * 1) * (404305441950940278679225 : Int) = (396893203354936353488896 : Int) * 1 * 404305441950940278679225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2)) = N3.frac (396893203354936353488896) (404305441950940278679225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2777232989135119248215231198469265839910151051520964455968263654324402863590618474781446187264303028527600343643970430529750251900666287671900333251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (404305441950940278679225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2726317242236365921337069301473537034847070339104990452762719115188909747457134412591772061946741106761664296920076028765998680373264722060902400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (396893203354936353488896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717 : Int) * 404305441950940278679225 * (2726317242236365921337069301473537034847070339104990452762719115188909747457134412591772061946741106761664296920076028765998680373264722060902400000000000 : Int) = (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717 : Int) * 2777232989135119248215231198469265839910151051520964455968263654324402863590618474781446187264303028527600343643970430529750251900666287671900333251953125 * (396893203354936353488896 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))) = N3.frac (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717) (2726317242236365921337069301473537034847070339104990452762719115188909747457134412591772061946741106761664296920076028765998680373264722060902400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2726317242236365921337069301473537034847070339104990452762719115188909747457134412591772061946741106761664296920076028765998680373264722060902400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1363158621118182960668534650736768517423535169552495226381359557594454873728567206295886030973370553380832148460038014382999340186632361030451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717 : Int) * (1363158621118182960668534650736768517423535169552495226381359557594454873728567206295886030973370553380832148460038014382999340186632361030451200000000000 : Int) = (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717 : Int) * 1 * 2726317242236365921337069301473537034847070339104990452762719115188909747457134412591772061946741106761664296920076028765998680373264722060902400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2)))) = N3.frac (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717) (1363158621118182960668534650736768517423535169552495226381359557594454873728567206295886030973370553380832148460038014382999340186632361030451200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G031082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G031082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G031082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1443889062485 : Int) * 274877906944 - (360972265621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G031082P04LogUp - q11EdgeS003G031082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1443889062484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (360972265621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1443889062484 : Int) = (1 : Int) * 1099511627776 * (360972265621 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G031082P04LogUp - q11EdgeS003G031082P04LogDown) / q11EdgeS003G031082P04LogDown) = N3.frac (1) (1443889062484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1363158621118182960668534650736768517423535169552495226381359557594454873728567206295886030973370553380832148460038014382999340186632361030451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9542110347827280724679742555157379621964746186867466584669516903161184116099970444071202216813593873665825039220266100680995381306426527213158400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((144118152956466685413314736458313595165160877714126782774591302264055410225879384076451961160378312912594003463385633899368743155672 : Int) * 1363158621118182960668534650736768517423535169552495226381359557594454873728567206295886030973370553380832148460038014382999340186632361030451200000000000 - (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717 : Int) * 528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625) * (9542110347827280724679742555157379621964746186867466584669516903161184116099970444071202216813593873665825039220266100680995381306426527213158400000000000 : Int) = (2599977972104087431006151894789679887624215570008438587593986876659597788537233107083895290015819467483832458792242860266216698366380361903918854014694077 : Int) * 528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 * 1363158621118182960668534650736768517423535169552495226381359557594454873728567206295886030973370553380832148460038014382999340186632361030451200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))))) = N3.frac (2599977972104087431006151894789679887624215570008438587593986876659597788537233107083895290015819467483832458792242860266216698366380361903918854014694077) (9542110347827280724679742555157379621964746186867466584669516903161184116099970444071202216813593873665825039220266100680995381306426527213158400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G031082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9542110347827280724679742555157379621964746186867466584669516903161184116099970444071202216813593873665825039220266100680995381306426527213158400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2599977972104087431006151894789679887624215570008438587593986876659597788537233107083895290015819467483832458792242860266216698366380361903918854014694077 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9542110347827280724679742555157379621964746186867466584669516903161184116099970444071202216813593873665825039220266100680995381306426527213158400000000000) * (93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 : Int) = (89981102112230919175698984854272758418535611039095277124738947546599477686535362146375980736522606105014057504909626137183816295652838460118044505263230742205397 : Int) * 9542110347827280724679742555157379621964746186867466584669516903161184116099970444071202216813593873665825039220266100680995381306426527213158400000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))))) + ((q11EdgeS003G031082P04LogK : Rat) * L2.lo)) = N3.frac (89981102112230919175698984854272758418535611039095277124738947546599477686535362146375980736522606105014057504909626137183816295652838460118044505263230742205397) (93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1363158621118182960668534650736768517423535169552495226381359557594454873728567206295886030973370553380832148460038014382999340186632361030451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((144118152956466685413314736458313595165160877714126782774591302264055410225879384076451961160378312912594003463385633899368743155672 : Int) * 1363158621118182960668534650736768517423535169552495226381359557594454873728567206295886030973370553380832148460038014382999340186632361030451200000000000 + (14278120365401068240733558878643880648245235405342123464761932913637360318861610389608939288147814731818919255377250851617618858853877985247717 : Int) * 528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625) * (1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000 : Int) = (519995594460796223224353370031989942385045979816774376653755321033252969865631230309591567094068923503580373007541545968299642057805405185574629161632423 : Int) * 528924219104013586098661133478963217704849371997052811883818230818221939854979705255242604369438302310938710825664827375212353515625 * 1363158621118182960668534650736768517423535169552495226381359557594454873728567206295886030973370553380832148460038014382999340186632361030451200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))))) = N3.frac (519995594460796223224353370031989942385045979816774376653755321033252969865631230309591567094068923503580373007541545968299642057805405185574629161632423) (1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1443889062484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((519995594460796223224353370031989942385045979816774376653755321033252969865631230309591567094068923503580373007541545968299642057805405185574629161632423 : Int) * 1443889062484 + (1 : Int) * 1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000) * (1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000 : Int) = (519995594462117946699619741973594846994604343583482307553149345781137094638269975067436987787488551906962251820815869160187136801679745595410149161632423 : Int) * 1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000 * 1443889062484 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))))) + ((q11EdgeS003G031082P04LogUp - q11EdgeS003G031082P04LogDown) / q11EdgeS003G031082P04LogDown)) = N3.frac (519995594462117946699619741973594846994604343583482307553149345781137094638269975067436987787488551906962251820815869160187136801679745595410149161632423) (1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G031082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((519995594462117946699619741973594846994604343583482307553149345781137094638269975067436987787488551906962251820815869160187136801679745595410149161632423 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000) * (93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 : Int) = (89981102114247543223565087641637227442690746688159049876630789328171305335351634462356945902906622340317280185853474568906324212461809477440435981579387622353963 : Int) * 1908422069565456144935948511031475924392949237373493316933903380632236823219994088814240443362718774733165007844053220136199076261285305442631680000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))))) + ((q11EdgeS003G031082P04LogUp - q11EdgeS003G031082P04LogDown) / q11EdgeS003G031082P04LogDown)) + ((q11EdgeS003G031082P04LogK : Rat) * L2.hi)) = N3.frac (89981102114247543223565087641637227442690746688159049876630789328171305335351634462356945902906622340317280185853474568906324212461809477440435981579387622353963) (93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1061711830955 : Int) * 93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 ≤ (89981102112230919175698984854272758418535611039095277124738947546599477686535362146375980736522606105014057504909626137183816295652838460118044505263230742205397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91687786566858719612878759252654131856406563160758653228018877462373879353166645629268551959802068432982152738272362917705246124631862962707432722940679602307072 rfl
  have hInt114 : (89981102112230919175698984854272758418535611039095277124738947546599477686535362146375980736522606105014057504909626137183816295652838460118044505263230742205397 : Int) * 1099511627776 < ((1061711830955 : Int)+1) * 93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1496884798642068714071851637554653514342911320368950137894373545059559280622128238614282188768184239535669910363048221757599395938708592108567277059320397692927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))))) + ((q11EdgeS003G031082P04LogK : Rat) * L2.lo))) = N3.frac (1061711830955) 1099511627776 := root129_rdn_cert (1061711830955 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1061711830980 : Int)-1) * 93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 < (89981102114247543223565087641637227442690746688159049876630789328171305335351634462356945902906622340317280185853474568906324212461809477440435981579387622353963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72557263276324614794502239622386743610614244478050113196788911297273805842952501122524899180773811155727894388061970718275468526687490744608836023672222974476287 rfl
  have hInt118 : (89981102114247543223565087641637227442690746688159049876630789328171305335351634462356945902906622340317280185853474568906324212461809477440435981579387622353963 : Int) * 1099511627776 ≤ (1061711830980 : Int) * 93184671365500788326950610890208785370749474481127603365913251007433438633788773867882834148570252672517822648635411139462845520570571554816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20627408089176173532448371267822041760135230003077490169124339710159632790836272745357934967796441516789928260573440421187376993883080810207163976327777025523712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))))) + ((q11EdgeS003G031082P04LogUp - q11EdgeS003G031082P04LogDown) / q11EdgeS003G031082P04LogDown)) + ((q11EdgeS003G031082P04LogK : Rat) * L2.hi))) = N3.frac (1061711830980) 1099511627776 := root129_rup_cert (1061711830980 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G031082P04LogPositive.lo = N3.frac (1061711830955) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G031082P04LogPositive.hi = N3.frac (265427957745) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1061711830955 : Int) * 1099511627776 = (1061711830955 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))))) + ((q11EdgeS003G031082P04LogK : Rat) * L2.lo))) = q11EdgeS003G031082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1061711830980 : Int) * 274877906944 = (265427957745 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P04LogY * q11EdgeS003G031082P04LogP6) / ((1 : Rat) - (q11EdgeS003G031082P04LogY ^ 2))))) + ((q11EdgeS003G031082P04LogUp - q11EdgeS003G031082P04LogDown) / q11EdgeS003G031082P04LogDown)) + ((q11EdgeS003G031082P04LogK : Rat) * L2.hi))) = q11EdgeS003G031082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G031082P04LogValue : QI := ⟨((1061711830955 : Rat) / 1099511627776), ((265427957745 : Rat) / 274877906944)⟩
theorem q11EdgeS003G031082P04LogValue_exact : logI q11EdgeS003G031082P04LogArgument = q11EdgeS003G031082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082P04LogArgument q11EdgeS003G031082P04LogK q11EdgeS003G031082P04LogPositive q11EdgeS003G031082P04LogValue q11EdgeS003G031082P04LogK_exact q11EdgeS003G031082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P04LogArgument = N3.frac (4424219215120477526906865148430065614448841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (4424219215120477526906865148430065614448841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4424219215120477526906865148430065614448840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P04LogPositive.lo = N3.frac (1061711830955) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G031082P04LogPositive.hi = N3.frac (265427957745) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G031082P04LogValue.lo = N3.frac (1061711830955) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G031082P04LogValue.hi = N3.frac (265427957745) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1061711830955 : Int) * 1099511627776 = (1061711830955 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G031082P04LogPositive.lo = q11EdgeS003G031082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (265427957745 : Int) * 274877906944 = (265427957745 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G031082P04LogPositive.hi = q11EdgeS003G031082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082P04AtanMagnitude : Rat := ((2027393633115005543971 : Rat) / 560262680825000000000)
def q11EdgeS003G031082P04AtanReduced : Rat := ((560262680825000000000 : Rat) / 2027393633115005543971)
def q11EdgeS003G031082P04AtanRatio : Rat := ((213657090184994456029 : Rat) / 8669837213285022175884)
def q11EdgeS003G031082P04AtanDown : Rat := ((27096062963 : Rat) / 1099511627776)
def q11EdgeS003G031082P04AtanUp : Rat := ((6774015741 : Rat) / 274877906944)
def q11EdgeS003G031082P04AtanIndex : Nat := 1
theorem q11EdgeS003G031082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082P04AtanArgument = q11EdgeS003G031082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082P04AtanArgument = N3.frac (2027393633115005543971) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (2027393633115005543971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2027393633115005543971 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082P04AtanMagnitude = N3.frac (2027393633115005543971) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2027393633115005543971 : Int) * 560262680825000000000 = (2027393633115005543971 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082P04AtanArgument = q11EdgeS003G031082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082P04AtanMagnitude = q11EdgeS003G031082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G031082P04AtanMagnitude = N3.frac (2027393633115005543971) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (2027393633115005543971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1467130952290005543970 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (2027393633115005543971 : Int) = (560262680825000000000 : Int) * 1 * (2027393633115005543971 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082P04AtanMagnitude) = N3.frac (560262680825000000000) (2027393633115005543971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082P04AtanReduced = N3.frac (560262680825000000000) (2027393633115005543971) := rfl
  have hInt14 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 2027393633115005543971 = (560262680825000000000 : Int) * 2027393633115005543971 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082P04AtanMagnitude) = q11EdgeS003G031082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082P04AtanIndex_exact : atIdx q11EdgeS003G031082P04AtanReduced = q11EdgeS003G031082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G031082P04AtanReduced = N3.frac (560262680825000000000) (2027393633115005543971) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2027393633115005543971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2027393633115005543970 rfl
  have hInt12 : (1 : Int) * 2027393633115005543971 ≤ (560262680825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2454707813484994456029 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2027393633115005543971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2027393633115005543970 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (560262680825000000000 : Int) * 8 < (3 : Int) * 2027393633115005543971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600079452745016631912 rfl
  have hBridge25 : q11EdgeS003G031082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082P04AtanIndex]
theorem q11EdgeS003G031082P04AtanRatio_exact : (q11EdgeS003G031082P04AtanReduced - (q11EdgeS003G031082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082P04AtanReduced * ((q11EdgeS003G031082P04AtanIndex : Rat) / 4)) = q11EdgeS003G031082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G031082P04AtanReduced = N3.frac (560262680825000000000) (2027393633115005543971) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8109574532460022175884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 4 - (1 : Int) * 2027393633115005543971) * (8109574532460022175884 : Int) = (213657090184994456029 : Int) * 2027393633115005543971 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082P04AtanReduced - ((q11EdgeS003G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (213657090184994456029) (8109574532460022175884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (1 : Int) * (2027393633115005543971 : Int) = (140065670206250000000 : Int) * 2027393633115005543971 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082P04AtanReduced * ((q11EdgeS003G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (140065670206250000000) (2027393633115005543971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2027393633115005543971 + (140065670206250000000 : Int) * 1) * (2027393633115005543971 : Int) = (2167459303321255543971 : Int) * 1 * 2027393633115005543971 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082P04AtanReduced * ((q11EdgeS003G031082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2167459303321255543971) (2027393633115005543971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8109574532460022175884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2027393633115005543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8669837213285022175884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2167459303321255543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (213657090184994456029 : Int) * 2027393633115005543971 * (8669837213285022175884 : Int) = (213657090184994456029 : Int) * 8109574532460022175884 * (2167459303321255543971 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P04AtanReduced - ((q11EdgeS003G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P04AtanReduced * ((q11EdgeS003G031082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (213657090184994456029) (8669837213285022175884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082P04AtanRatio = N3.frac (213657090184994456029) (8669837213285022175884) := rfl
  have hInt35 : (8669837213285022175884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8669837213285022175884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (213657090184994456029 : Int) * 8669837213285022175884 = (213657090184994456029 : Int) * 8669837213285022175884 := rfl
  have hBridge38 : ((q11EdgeS003G031082P04AtanReduced - ((q11EdgeS003G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P04AtanReduced * ((q11EdgeS003G031082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082P04AtanDown_exact : rdn q11EdgeS003G031082P04AtanRatio = q11EdgeS003G031082P04AtanDown := by
  have hBridge1 : q11EdgeS003G031082P04AtanRatio = N3.frac (213657090184994456029) (8669837213285022175884) := rfl
  have hInt2 : 0 < (8669837213285022175884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27096062963 : Int) * 8669837213285022175884 ≤ (213657090184994456029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5055466375377322877212 rfl
  have hInt4 : (213657090184994456029 : Int) * 1099511627776 < ((27096062963 : Int)+1) * 8669837213285022175884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3614370837907699298671 rfl
  have hBridge5 : (rdn q11EdgeS003G031082P04AtanRatio) = N3.frac (27096062963) 1099511627776 := root129_rdn_cert (27096062963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27096062963 : Int) * 1099511627776 = (27096062963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082P04AtanRatio) = q11EdgeS003G031082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082P04AtanUp_exact : rup q11EdgeS003G031082P04AtanRatio = q11EdgeS003G031082P04AtanUp := by
  have hBridge1 : q11EdgeS003G031082P04AtanRatio = N3.frac (213657090184994456029) (8669837213285022175884) := rfl
  have hInt2 : 0 < (8669837213285022175884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27096062964 : Int)-1) * 8669837213285022175884 < (213657090184994456029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5055466375377322877211 rfl
  have hInt4 : (213657090184994456029 : Int) * 1099511627776 ≤ (27096062964 : Int) * 8669837213285022175884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3614370837907699298672 rfl
  have hBridge5 : (rup q11EdgeS003G031082P04AtanRatio) = N3.frac (27096062964) 1099511627776 := root129_rup_cert (27096062964 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P04AtanUp = N3.frac (6774015741) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27096062964 : Int) * 274877906944 = (6774015741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082P04AtanRatio) = q11EdgeS003G031082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082P04AtanH0 : Rat := ((8945685176481022855422056592476561545492559241501416870497244497458999517335062536348888932437195992211174847769766495709613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G031082P04AtanH1 : Rat := ((2466166447554790934762846534867428862723325744421971204316087116601580594381602681083647136368867483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G031082P04AtanH2 : Rat := ((1223894117018624324315783232534426903737731851716240563722416153782221714013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G031082P04AtanH3 : Rat := ((144620351682525680910807152120111037438694996092079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G031082P04AtanH4 : Rat := ((13291576246108067178713615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G031082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P04AtanP1 : Rat := ((734196628094860339369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G031082P04AtanP2 : Rat := ((539044688705862666600309379449201851318161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G031082P04AtanP3 : Rat := ((395764792840288015754730464121989145744096243273331832452980409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G031082P04AtanP4 : Rat := ((290569176422000386275065684397436761951650781699367285377145425891701221333248421921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G031082P04AtanP5 : Rat := ((213334909557333279303412495763012103072847802469689630579189995178763216142905472957143210334609758907849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G031082P04AtanP6 : Rat := ((156629771251916088256611199719627146467147897625600949249367616124426413474343316872889645907167293611110928309349826937807281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G031082P04AtanH6_exact : hsum (-q11EdgeS003G031082P04AtanDown ^ 2) 6 0 = q11EdgeS003G031082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge8 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (-734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082P04AtanH5_exact : hsum (-q11EdgeS003G031082P04AtanDown ^ 2) 5 1 = q11EdgeS003G031082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge8 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (-734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-734196628094860339369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH6)) = q11EdgeS003G031082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P04AtanDown ^ 2) 5 0 q11EdgeS003G031082P04AtanH6 q11EdgeS003G031082P04AtanH5 q11EdgeS003G031082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_788a7d49555c7ad3 : q11EdgeS003G031082P04AtanH4 = N3.frac (13291576246108067178713615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanH4_exact : hsum (-q11EdgeS003G031082P04AtanDown ^ 2) 4 2 = q11EdgeS003G031082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge8 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (-734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P04AtanH4 = N3.frac (13291576246108067178713615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_788a7d49555c7ad3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-734196628094860339369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-734196628094860339369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH5) = N3.frac (-734196628094860339369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-734196628094860339369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291576246108067178713615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH5)) = N3.frac (13291576246108067178713615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291576246108067178713615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291576246108067178713615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH5)) = q11EdgeS003G031082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P04AtanDown ^ 2) 4 1 q11EdgeS003G031082P04AtanH5 q11EdgeS003G031082P04AtanH4 q11EdgeS003G031082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_40346483a71258d2 : q11EdgeS003G031082P04AtanH3 = N3.frac (144620351682525680910807152120111037438694996092079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanH3_exact : hsum (-q11EdgeS003G031082P04AtanDown ^ 2) 3 3 = q11EdgeS003G031082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge8 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (-734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P04AtanH3 = N3.frac (144620351682525680910807152120111037438694996092079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40346483a71258d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P04AtanH4 = N3.frac (13291576246108067178713615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_788a7d49555c7ad3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-734196628094860339369 : Int) * (13291576246108067178713615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9758630461958284479663759828711643891760808935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH4) = N3.frac (-9758630461958284479663759828711643891760808935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9758630461958284479663759828711643891760808935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144620351682525680910807152120111037438694996092079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH4)) = N3.frac (144620351682525680910807152120111037438694996092079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144620351682525680910807152120111037438694996092079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144620351682525680910807152120111037438694996092079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH4)) = q11EdgeS003G031082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P04AtanDown ^ 2) 3 2 q11EdgeS003G031082P04AtanH4 q11EdgeS003G031082P04AtanH3 q11EdgeS003G031082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce76b09e770df7d4 : q11EdgeS003G031082P04AtanH2 = N3.frac (1223894117018624324315783232534426903737731851716240563722416153782221714013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanH2_exact : hsum (-q11EdgeS003G031082P04AtanDown ^ 2) 2 4 = q11EdgeS003G031082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge8 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (-734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P04AtanH2 = N3.frac (1223894117018624324315783232534426903737731851716240563722416153782221714013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce76b09e770df7d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P04AtanH3 = N3.frac (144620351682525680910807152120111037438694996092079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40346483a71258d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-734196628094860339369 : Int) * (144620351682525680910807152120111037438694996092079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-106179774559203217088387096083125546142897763712674851171388742712758151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH3) = N3.frac (-106179774559203217088387096083125546142897763712674851171388742712758151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-106179774559203217088387096083125546142897763712674851171388742712758151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223894117018624324315783232534426903737731851716240563722416153782221714013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH3)) = N3.frac (1223894117018624324315783232534426903737731851716240563722416153782221714013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223894117018624324315783232534426903737731851716240563722416153782221714013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223894117018624324315783232534426903737731851716240563722416153782221714013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH3)) = q11EdgeS003G031082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P04AtanDown ^ 2) 2 3 q11EdgeS003G031082P04AtanH3 q11EdgeS003G031082P04AtanH2 q11EdgeS003G031082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0419e5051c529f24 : q11EdgeS003G031082P04AtanH1 = N3.frac (2466166447554790934762846534867428862723325744421971204316087116601580594381602681083647136368867483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanH1_exact : hsum (-q11EdgeS003G031082P04AtanDown ^ 2) 1 5 = q11EdgeS003G031082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge8 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (-734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P04AtanH1 = N3.frac (2466166447554790934762846534867428862723325744421971204316087116601580594381602681083647136368867483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0419e5051c529f24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P04AtanH2 = N3.frac (1223894117018624324315783232534426903737731851716240563722416153782221714013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce76b09e770df7d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-734196628094860339369 : Int) * (1223894117018624324315783232534426903737731851716240563722416153782221714013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-898578933860210403403535758403829642797978899962744972745940433083188895037154192874074042877797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH2) = N3.frac (-898578933860210403403535758403829642797978899962744972745940433083188895037154192874074042877797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-898578933860210403403535758403829642797978899962744972745940433083188895037154192874074042877797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466166447554790934762846534867428862723325744421971204316087116601580594381602681083647136368867483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH2)) = N3.frac (2466166447554790934762846534867428862723325744421971204316087116601580594381602681083647136368867483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466166447554790934762846534867428862723325744421971204316087116601580594381602681083647136368867483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466166447554790934762846534867428862723325744421971204316087116601580594381602681083647136368867483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH2)) = q11EdgeS003G031082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P04AtanDown ^ 2) 1 4 q11EdgeS003G031082P04AtanH2 q11EdgeS003G031082P04AtanH1 q11EdgeS003G031082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4f9182db49d64a55 : q11EdgeS003G031082P04AtanH0 = N3.frac (8945685176481022855422056592476561545492559241501416870497244497458999517335062536348888932437195992211174847769766495709613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanH0_exact : hsum (-q11EdgeS003G031082P04AtanDown ^ 2) 0 6 = q11EdgeS003G031082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge8 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (-734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P04AtanH0 = N3.frac (8945685176481022855422056592476561545492559241501416870497244497458999517335062536348888932437195992211174847769766495709613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f9182db49d64a55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P04AtanH1 = N3.frac (2466166447554790934762846534867428862723325744421971204316087116601580594381602681083647136368867483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0419e5051c529f24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-734196628094860339369 : Int) * (2466166447554790934762846534867428862723325744421971204316087116601580594381602681083647136368867483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1810651090115407735703338513874599059871330651842601460990172954344492953292203042832216678481593714229643115803568838227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH1) = N3.frac (-1810651090115407735703338513874599059871330651842601460990172954344492953292203042832216678481593714229643115803568838227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1810651090115407735703338513874599059871330651842601460990172954344492953292203042832216678481593714229643115803568838227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945685176481022855422056592476561545492559241501416870497244497458999517335062536348888932437195992211174847769766495709613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH1)) = N3.frac (8945685176481022855422056592476561545492559241501416870497244497458999517335062536348888932437195992211174847769766495709613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945685176481022855422056592476561545492559241501416870497244497458999517335062536348888932437195992211174847769766495709613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945685176481022855422056592476561545492559241501416870497244497458999517335062536348888932437195992211174847769766495709613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P04AtanDown ^ 2)) * q11EdgeS003G031082P04AtanH1)) = q11EdgeS003G031082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P04AtanDown ^ 2) 0 5 q11EdgeS003G031082P04AtanH1 q11EdgeS003G031082P04AtanH0 q11EdgeS003G031082P04AtanH1_exact hBridge33
theorem q11EdgeS003G031082P04AtanP0_exact : (q11EdgeS003G031082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a8dcc9c850b246d5 : q11EdgeS003G031082P04AtanP1 = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanP1_exact : (q11EdgeS003G031082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G031082P04AtanP1 = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8dcc9c850b246d5
  have hBridge2 : q11EdgeS003G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge10 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (734196628094860339369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P04AtanP0 * (q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (734196628094860339369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (734196628094860339369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P04AtanP0 * (q11EdgeS003G031082P04AtanDown ^ 2)) = q11EdgeS003G031082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04AtanDown ^ 2) 0 q11EdgeS003G031082P04AtanP0 q11EdgeS003G031082P04AtanP1 q11EdgeS003G031082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af602c63cd99af23 : q11EdgeS003G031082P04AtanP2 = N3.frac (539044688705862666600309379449201851318161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanP2_exact : (q11EdgeS003G031082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G031082P04AtanP2 = N3.frac (539044688705862666600309379449201851318161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af602c63cd99af23
  have hBridge2 : q11EdgeS003G031082P04AtanP1 = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8dcc9c850b246d5
  have hBridge3 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge10 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (734196628094860339369 : Int) * (734196628094860339369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (539044688705862666600309379449201851318161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P04AtanP1 * (q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (539044688705862666600309379449201851318161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (539044688705862666600309379449201851318161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (539044688705862666600309379449201851318161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P04AtanP1 * (q11EdgeS003G031082P04AtanDown ^ 2)) = q11EdgeS003G031082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04AtanDown ^ 2) 1 q11EdgeS003G031082P04AtanP1 q11EdgeS003G031082P04AtanP2 q11EdgeS003G031082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2a90851ac8f99cdf : q11EdgeS003G031082P04AtanP3 = N3.frac (395764792840288015754730464121989145744096243273331832452980409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanP3_exact : (q11EdgeS003G031082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G031082P04AtanP3 = N3.frac (395764792840288015754730464121989145744096243273331832452980409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a90851ac8f99cdf
  have hBridge2 : q11EdgeS003G031082P04AtanP2 = N3.frac (539044688705862666600309379449201851318161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af602c63cd99af23
  have hBridge3 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge10 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (539044688705862666600309379449201851318161 : Int) * (734196628094860339369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (395764792840288015754730464121989145744096243273331832452980409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P04AtanP2 * (q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (395764792840288015754730464121989145744096243273331832452980409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (395764792840288015754730464121989145744096243273331832452980409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (395764792840288015754730464121989145744096243273331832452980409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P04AtanP2 * (q11EdgeS003G031082P04AtanDown ^ 2)) = q11EdgeS003G031082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04AtanDown ^ 2) 2 q11EdgeS003G031082P04AtanP2 q11EdgeS003G031082P04AtanP3 q11EdgeS003G031082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2749480f97bfac7e : q11EdgeS003G031082P04AtanP4 = N3.frac (290569176422000386275065684397436761951650781699367285377145425891701221333248421921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanP4_exact : (q11EdgeS003G031082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G031082P04AtanP4 = N3.frac (290569176422000386275065684397436761951650781699367285377145425891701221333248421921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2749480f97bfac7e
  have hBridge2 : q11EdgeS003G031082P04AtanP3 = N3.frac (395764792840288015754730464121989145744096243273331832452980409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a90851ac8f99cdf
  have hBridge3 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge10 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (395764792840288015754730464121989145744096243273331832452980409 : Int) * (734196628094860339369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (290569176422000386275065684397436761951650781699367285377145425891701221333248421921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P04AtanP3 * (q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (290569176422000386275065684397436761951650781699367285377145425891701221333248421921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290569176422000386275065684397436761951650781699367285377145425891701221333248421921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (290569176422000386275065684397436761951650781699367285377145425891701221333248421921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P04AtanP3 * (q11EdgeS003G031082P04AtanDown ^ 2)) = q11EdgeS003G031082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04AtanDown ^ 2) 3 q11EdgeS003G031082P04AtanP3 q11EdgeS003G031082P04AtanP4 q11EdgeS003G031082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e1ec75a9b61ea11f : q11EdgeS003G031082P04AtanP5 = N3.frac (213334909557333279303412495763012103072847802469689630579189995178763216142905472957143210334609758907849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanP5_exact : (q11EdgeS003G031082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G031082P04AtanP5 = N3.frac (213334909557333279303412495763012103072847802469689630579189995178763216142905472957143210334609758907849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1ec75a9b61ea11f
  have hBridge2 : q11EdgeS003G031082P04AtanP4 = N3.frac (290569176422000386275065684397436761951650781699367285377145425891701221333248421921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2749480f97bfac7e
  have hBridge3 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge10 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290569176422000386275065684397436761951650781699367285377145425891701221333248421921 : Int) * (734196628094860339369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (213334909557333279303412495763012103072847802469689630579189995178763216142905472957143210334609758907849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P04AtanP4 * (q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (213334909557333279303412495763012103072847802469689630579189995178763216142905472957143210334609758907849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213334909557333279303412495763012103072847802469689630579189995178763216142905472957143210334609758907849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (213334909557333279303412495763012103072847802469689630579189995178763216142905472957143210334609758907849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P04AtanP4 * (q11EdgeS003G031082P04AtanDown ^ 2)) = q11EdgeS003G031082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04AtanDown ^ 2) 4 q11EdgeS003G031082P04AtanP4 q11EdgeS003G031082P04AtanP5 q11EdgeS003G031082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_450842e8ddfd2b95 : q11EdgeS003G031082P04AtanP6 = N3.frac (156629771251916088256611199719627146467147897625600949249367616124426413474343316872889645907167293611110928309349826937807281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanP6_exact : (q11EdgeS003G031082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G031082P04AtanP6 = N3.frac (156629771251916088256611199719627146467147897625600949249367616124426413474343316872889645907167293611110928309349826937807281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_450842e8ddfd2b95
  have hBridge2 : q11EdgeS003G031082P04AtanP5 = N3.frac (213334909557333279303412495763012103072847802469689630579189995178763216142905472957143210334609758907849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1ec75a9b61ea11f
  have hBridge3 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27096062963 : Int) * (27096062963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734196628094860339369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P04AtanDown ^ 2) = (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanDown) := pow_two q11EdgeS003G031082P04AtanDown
  have hBridge10 : (q11EdgeS003G031082P04AtanDown ^ 2) = N3.frac (734196628094860339369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213334909557333279303412495763012103072847802469689630579189995178763216142905472957143210334609758907849 : Int) * (734196628094860339369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (156629771251916088256611199719627146467147897625600949249367616124426413474343316872889645907167293611110928309349826937807281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P04AtanP5 * (q11EdgeS003G031082P04AtanDown ^ 2)) = N3.frac (156629771251916088256611199719627146467147897625600949249367616124426413474343316872889645907167293611110928309349826937807281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156629771251916088256611199719627146467147897625600949249367616124426413474343316872889645907167293611110928309349826937807281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (156629771251916088256611199719627146467147897625600949249367616124426413474343316872889645907167293611110928309349826937807281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P04AtanP5 * (q11EdgeS003G031082P04AtanDown ^ 2)) = q11EdgeS003G031082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P04AtanDown ^ 2) 5 q11EdgeS003G031082P04AtanP5 q11EdgeS003G031082P04AtanP6 q11EdgeS003G031082P04AtanP5_exact hBridge19
def q11EdgeS003G031082P04AtanSeries : QI := ⟨((3809454654084226114524339101459203136780560375189020978572961458502789177775737304821412987825963639328605573377592945783088623292819391171314623955245343621477 : Rat) / (45045 * 2 ^ 520)), ((3809454654224845278002734239017782069232824599073961498704681070737757688366566062121623188126687098967628490543319414963232902215588173058227023194838511468187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G031082P04AtanShifted : QI := ⟨((3975505352723938165115730711207839397836555893653346064902902299991738865418202267965283829413019956303246855005824257156596379582915624953407851891588528736224817438520472149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3975505352737348653605608407069575909740664317399413291084277929925088827915627572742355113992952252723047004559058518632073273128962648453582809089640019907799161797381754283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G031082P04AtanPositive : QI := ⟨((19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G031082P04AtanValue : QI := ⟨((1430661357817 : Rat) / 1099511627776), ((1430661357819 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_daca372b639f993f : q11EdgeS003G031082P04AtanSeries.lo = N3.frac (3809454654084226114524339101459203136780560375189020978572961458502789177775737304821412987825963639328605573377592945783088623292819391171314623955245343621477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7f84a99e5c3c70e : q11EdgeS003G031082P04AtanSeries.hi = N3.frac (3809454654224845278002734239017782069232824599073961498704681070737757688366566062121623188126687098967628490543319414963232902215588173058227023194838511468187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanSeries_exact : atser q11EdgeS003G031082P04AtanRatio = q11EdgeS003G031082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082P04AtanRatio q11EdgeS003G031082P04AtanDown q11EdgeS003G031082P04AtanUp q11EdgeS003G031082P04AtanH0 q11EdgeS003G031082P04AtanP6 q11EdgeS003G031082P04AtanSeries
    q11EdgeS003G031082P04AtanDown_exact q11EdgeS003G031082P04AtanUp_exact q11EdgeS003G031082P04AtanH0_exact q11EdgeS003G031082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P04AtanDown = N3.frac (27096062963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082P04AtanUp = N3.frac (6774015741) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G031082P04AtanH0 = N3.frac (8945685176481022855422056592476561545492559241501416870497244497458999517335062536348888932437195992211174847769766495709613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f9182db49d64a55
  have hBridge7 : q11EdgeS003G031082P04AtanP6 = N3.frac (156629771251916088256611199719627146467147897625600949249367616124426413474343316872889645907167293611110928309349826937807281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_450842e8ddfd2b95
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27096062963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27096062963 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G031082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27096062963 : Int) * (8945685176481022855422056592476561545492559241501416870497244497458999517335062536348888932437195992211174847769766495709613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (242392848789105562065158091368694143738410974055729914176703754021154344432697464452451970648412115648125251267371533095555543212363319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanH0) = N3.frac (242392848789105562065158091368694143738410974055729914176703754021154344432697464452451970648412115648125251267371533095555543212363319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27096062963 : Int) * (156629771251916088256611199719627146467147897625600949249367616124426413474343316872889645907167293611110928309349826937807281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4244050143722205661793801968613985107557862445096361521573432514440672141761078099066078113251380240660969349847522052299979571135833603 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanP6) = N3.frac (4244050143722205661793801968613985107557862445096361521573432514440672141761078099066078113251380240660969349847522052299979571135833603) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4244050143722205661793801968613985107557862445096361521573432514440672141761078099066078113251380240660969349847522052299979571135833603 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4244050143722205661793801968613985107557862445096361521573432514440672141761078099066078113251380240660969349847522052299979571135833603 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanP6) / (13 : Rat)) = N3.frac (4244050143722205661793801968613985107557862445096361521573432514440672141761078099066078113251380240660969349847522052299979571135833603) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((242392848789105562065158091368694143738410974055729914176703754021154344432697464452451970648412115648125251267371533095555543212363319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4244050143722205661793801968613985107557862445096361521573432514440672141761078099066078113251380240660969349847522052299979571135833603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3809454654084226114524339101459203136780560375189020978572961458502789177775737304821412987825963639328605573377592945783088623292819391171314623955245343621477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanH0) - ((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanP6) / (13 : Rat))) = N3.frac (3809454654084226114524339101459203136780560375189020978572961458502789177775737304821412987825963639328605573377592945783088623292819391171314623955245343621477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((242392848789105562065158091368694143738410974055729914176703754021154344432697464452451970648412115648125251267371533095555543212363319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4244050143722205661793801968613985107557862445096361521573432514440672141761078099066078113251380240660969349847522052299979571135833603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3809454654084226114553750368955198022016791422831515895368337445247306963120241192146486845768367910555133494702425010850869140887262718993753482383216670490267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanH0) + ((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanP6) / (13 : Rat))) = N3.frac (3809454654084226114553750368955198022016791422831515895368337445247306963120241192146486845768367910555133494702425010850869140887262718993753482383216670490267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6774015741 : Int) * 1099511627776 - (27096062963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G031082P04AtanUp - q11EdgeS003G031082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3809454654084226114553750368955198022016791422831515895368337445247306963120241192146486845768367910555133494702425010850869140887262718993753482383216670490267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3809454654224845278002734239017782069232824599073961498704681070737757688366566062121623188126687098967628490543319414963232902215588173058227023194838511468187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanH0) + ((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P04AtanUp - q11EdgeS003G031082P04AtanDown)) = N3.frac (3809454654224845278002734239017782069232824599073961498704681070737757688366566062121623188126687098967628490543319414963232902215588173058227023194838511468187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G031082P04AtanSeries.lo = N3.frac (3809454654084226114524339101459203136780560375189020978572961458502789177775737304821412987825963639328605573377592945783088623292819391171314623955245343621477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daca372b639f993f
  have hBridge52 : q11EdgeS003G031082P04AtanSeries.hi = N3.frac (3809454654224845278002734239017782069232824599073961498704681070737757688366566062121623188126687098967628490543319414963232902215588173058227023194838511468187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7f84a99e5c3c70e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3809454654084226114524339101459203136780560375189020978572961458502789177775737304821412987825963639328605573377592945783088623292819391171314623955245343621477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3809454654084226114524339101459203136780560375189020978572961458502789177775737304821412987825963639328605573377592945783088623292819391171314623955245343621477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanH0) - ((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanP6) / (13 : Rat))) = q11EdgeS003G031082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3809454654224845278002734239017782069232824599073961498704681070737757688366566062121623188126687098967628490543319414963232902215588173058227023194838511468187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3809454654224845278002734239017782069232824599073961498704681070737757688366566062121623188126687098967628490543319414963232902215588173058227023194838511468187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanH0) + ((q11EdgeS003G031082P04AtanDown * q11EdgeS003G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P04AtanUp - q11EdgeS003G031082P04AtanDown)) = q11EdgeS003G031082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_45d79327e5ad7843 : q11EdgeS003G031082P04AtanShifted.lo = N3.frac (3975505352723938165115730711207839397836555893653346064902902299991738865418202267965283829413019956303246855005824257156596379582915624953407851891588528736224817438520472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bc27a2db5bcc232 : q11EdgeS003G031082P04AtanShifted.hi = N3.frac (3975505352737348653605608407069575909740664317399413291084277929925088827915627572742355113992952252723047004559058518632073273128962648453582809089640019907799161797381754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanShifted_exact : atanS q11EdgeS003G031082P04AtanReduced = q11EdgeS003G031082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082P04AtanReduced q11EdgeS003G031082P04AtanRatio q11EdgeS003G031082P04AtanIndex q11EdgeS003G031082P04AtanSeries q11EdgeS003G031082P04AtanShifted
    q11EdgeS003G031082P04AtanIndex_exact q11EdgeS003G031082P04AtanRatio_exact q11EdgeS003G031082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082P04AtanSeries.lo = N3.frac (3809454654084226114524339101459203136780560375189020978572961458502789177775737304821412987825963639328605573377592945783088623292819391171314623955245343621477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daca372b639f993f
  have hBridge9 : q11EdgeS003G031082P04AtanSeries.hi = N3.frac (3809454654224845278002734239017782069232824599073961498704681070737757688366566062121623188126687098967628490543319414963232902215588173058227023194838511468187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7f84a99e5c3c70e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3809454654084226114524339101459203136780560375189020978572961458502789177775737304821412987825963639328605573377592945783088623292819391171314623955245343621477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3975505352723938165115730711207839397836555893653346064902902299991738865418202267965283829413019956303246855005824257156596379582915624953407851891588528736224817438520472149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082P04AtanSeries.lo) = N3.frac (3975505352723938165115730711207839397836555893653346064902902299991738865418202267965283829413019956303246855005824257156596379582915624953407851891588528736224817438520472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3809454654224845278002734239017782069232824599073961498704681070737757688366566062121623188126687098967628490543319414963232902215588173058227023194838511468187 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3975505352737348653605608407069575909740664317399413291084277929925088827915627572742355113992952252723047004559058518632073273128962648453582809089640019907799161797381754283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082P04AtanSeries.hi) = N3.frac (3975505352737348653605608407069575909740664317399413291084277929925088827915627572742355113992952252723047004559058518632073273128962648453582809089640019907799161797381754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082P04AtanShifted.lo = N3.frac (3975505352723938165115730711207839397836555893653346064902902299991738865418202267965283829413019956303246855005824257156596379582915624953407851891588528736224817438520472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45d79327e5ad7843
  have hBridge21 : q11EdgeS003G031082P04AtanShifted.hi = N3.frac (3975505352737348653605608407069575909740664317399413291084277929925088827915627572742355113992952252723047004559058518632073273128962648453582809089640019907799161797381754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bc27a2db5bcc232
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3975505352723938165115730711207839397836555893653346064902902299991738865418202267965283829413019956303246855005824257156596379582915624953407851891588528736224817438520472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3975505352723938165115730711207839397836555893653346064902902299991738865418202267965283829413019956303246855005824257156596379582915624953407851891588528736224817438520472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082P04AtanSeries.lo) = q11EdgeS003G031082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3975505352737348653605608407069575909740664317399413291084277929925088827915627572742355113992952252723047004559058518632073273128962648453582809089640019907799161797381754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3975505352737348653605608407069575909740664317399413291084277929925088827915627572742355113992952252723047004559058518632073273128962648453582809089640019907799161797381754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082P04AtanSeries.hi) = q11EdgeS003G031082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_01874c9ceeca3083 : q11EdgeS003G031082P04AtanPositive.lo = N3.frac (19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e29dcac983e63da9 : q11EdgeS003G031082P04AtanPositive.hi = N3.frac (19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P04AtanPositive_exact : atanP q11EdgeS003G031082P04AtanMagnitude = q11EdgeS003G031082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082P04AtanMagnitude q11EdgeS003G031082P04AtanReduced q11EdgeS003G031082P04AtanShifted q11EdgeS003G031082P04AtanPositive
    q11EdgeS003G031082P04AtanReduced_exact q11EdgeS003G031082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P04AtanMagnitude = N3.frac (2027393633115005543971) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (2027393633115005543971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1467130952290005543970 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082P04AtanShifted.lo = N3.frac (3975505352723938165115730711207839397836555893653346064902902299991738865418202267965283829413019956303246855005824257156596379582915624953407851891588528736224817438520472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45d79327e5ad7843
  have hBridge24 : q11EdgeS003G031082P04AtanShifted.hi = N3.frac (3975505352737348653605608407069575909740664317399413291084277929925088827915627572742355113992952252723047004559058518632073273128962648453582809089640019907799161797381754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bc27a2db5bcc232
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3975505352737348653605608407069575909740664317399413291084277929925088827915627572742355113992952252723047004559058518632073273128962648453582809089640019907799161797381754283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P04AtanShifted.hi) = N3.frac (19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3975505352723938165115730711207839397836555893653346064902902299991738865418202267965283829413019956303246855005824257156596379582915624953407851891588528736224817438520472149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P04AtanShifted.lo) = N3.frac (19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082P04AtanPositive.lo = N3.frac (19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01874c9ceeca3083
  have hBridge46 : q11EdgeS003G031082P04AtanPositive.hi = N3.frac (19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e29dcac983e63da9
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P04AtanShifted.hi) = q11EdgeS003G031082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P04AtanShifted.lo) = q11EdgeS003G031082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082P04AtanValue_exact : atanI q11EdgeS003G031082P04AtanArgument = q11EdgeS003G031082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082P04AtanArgument q11EdgeS003G031082P04AtanMagnitude q11EdgeS003G031082P04AtanPositive q11EdgeS003G031082P04AtanValue
    q11EdgeS003G031082P04AtanMagnitude_exact q11EdgeS003G031082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P04AtanArgument = N3.frac (2027393633115005543971) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (2027393633115005543971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2027393633115005543971 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P04AtanPositive.lo = N3.frac (19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01874c9ceeca3083
  have hBridge10 : q11EdgeS003G031082P04AtanPositive.hi = N3.frac (19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e29dcac983e63da9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1430661357817 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9315435700165945698679948771182068867070398222224286285805372543826304501540328774858266929787112347518337443865223400418094849739691856328852520613371510472957197164899991552 rfl
  have hInt13 : (19185867625723148276367360220795822547188768496532513266803504396747528326269074079866250833706935098763629821438794575778155942330769446953520962888974924235685757934764257877 : Int) * 1099511627776 < ((1430661357817 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5429552293102225354794464218177851514089465874176699058422113423762730184364527757613423201094922928367831624787370939442924282371248896679865831912972681527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G031082P04AtanPositive.lo) = N3.frac (1430661357817) 1099511627776 := root129_rdn_cert (1430661357817 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1430661357819 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9315435816735940871379019445001085532428502795946987102056828125659334787366118681394132866721751625736915839694710757041886824875809850728753533405383411613317128443444330495 rfl
  have hInt17 : (19185867625736558764930962856623899914360248985225380094890679347162883215487636814481267291716391677845788421646439013633063681220079442153001015747581119172303694056257260971 : Int) * 1099511627776 ≤ (1430661357819 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5429552176532230182095393544358834848731361300453998242170657841929699898538737851077557264160283650149253228957883582819132307235130902279964819120960780386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G031082P04AtanPositive.hi) = N3.frac (1430661357819) 1099511627776 := root129_rup_cert (1430661357819 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082P04AtanValue.lo = N3.frac (1430661357817) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082P04AtanValue.hi = N3.frac (1430661357819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1430661357817 : Int) * 1099511627776 = (1430661357817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082P04AtanPositive.lo) = q11EdgeS003G031082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1430661357819 : Int) * 1099511627776 = (1430661357819 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082P04AtanPositive.hi) = q11EdgeS003G031082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082P04 : EV := ⟨⟨((-270704042109 : Rat) / 1099511627776), ((-33838005261 : Rat) / 137438953472)⟩, ⟨((1061711830955 : Rat) / 2199023255552), ((265427957745 : Rat) / 549755813888)⟩, ⟨((1430661357817 : Rat) / 1099511627776), ((1430661357819 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G031082P04AtU_exact : edge q11EdgeS003G031082P04U q11EdgeS003G031082Y = q11EdgeS003G031082P04 := by
  refine q11Edge082_exact q11EdgeS003G031082P04U q11EdgeS003G031082Y q11EdgeS003G031082P04LogArgument q11EdgeS003G031082P04AtanArgument q11EdgeS003G031082P04LogValue q11EdgeS003G031082P04AtanValue q11EdgeS003G031082P04
    q11EdgeS003G031082P04LogArgument_exact q11EdgeS003G031082P04AtanArgument_exact q11EdgeS003G031082P04LogValue_exact q11EdgeS003G031082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P04U = N3.frac (2027393633115005543971) (1297885322022877645000) := rfl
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
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (2027393633115005543971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2027393633115005543971 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082P04LogValue.lo = N3.frac (1061711830955) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G031082P04LogValue.hi = N3.frac (265427957745) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1061711830955 : Int) * (2199023255552 : Int) = (1061711830955 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.lo) = N3.frac (1061711830955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (265427957745 : Int) * (549755813888 : Int) = (265427957745 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.hi) = N3.frac (265427957745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082P04AtanValue.lo = N3.frac (1430661357817) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082P04AtanValue.hi = N3.frac (1430661357819) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1061711830955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1137311424597 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1137311424597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2027393633115005543971 : Int) * (-1137311424597 : Int) * (2854080006167904281131262935040000 : Int) = (-2305777941096914509951210934454687 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2305777941096914509951210934454687) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (1430661357817 : Int) * (4459500009637350439267598336 : Int) = (2504831774010271842996953125 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082P04AtanValue.lo) = N3.frac (2504831774010271842996953125) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2305777941096914509951210934454687 : Int) * 4459500009637350439267598336 + (2504831774010271842996953125 : Int) * 2854080006167904281131262935040000) * (2854080006167904281131262935040000 : Int) = (-702685605730340530433160934454687 : Int) * 2854080006167904281131262935040000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P04AtanValue.lo)) = N3.frac (-702685605730340530433160934454687) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((265427957745 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-284327856143 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.hi) - (1 : Rat)) = N3.frac (-284327856143) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2027393633115005543971 : Int) * (-284327856143 : Int) * (713520001541976070282815733760000 : Int) = (-576444485261557417280833948963853 : Int) * 1297885322022877645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.hi) - (1 : Rat))) = N3.frac (-576444485261557417280833948963853) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (1430661357819 : Int) * (4459500009637350439267598336 : Int) = (2504831774013773484752109375 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082P04AtanValue.hi) = N3.frac (2504831774013773484752109375) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-576444485261557417280833948963853 : Int) * 4459500009637350439267598336 + (2504831774013773484752109375 : Int) * 713520001541976070282815733760000) * (713520001541976070282815733760000 : Int) = (-175671401419353659720496448963853 : Int) * 713520001541976070282815733760000 * 4459500009637350439267598336 := rfl
  have hBridge77 : ((q11EdgeS003G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P04AtanValue.hi)) = N3.frac (-175671401419353659720496448963853) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2854080006167904281131262935040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-270704042109 : Int) * 2854080006167904281131262935040000 ≤ (-702685605730340530433160934454687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800070316286730312172945316773888 rfl
  have hInt80 : (-702685605730340530433160934454687 : Int) * 1099511627776 < ((-270704042109 : Int)+1) * 2854080006167904281131262935040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2054009689881173968958317618266111 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P04AtanValue.lo))) = N3.frac (-270704042109) 1099511627776 := root129_rdn_cert (-270704042109 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (713520001541976070282815733760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-270704042088 : Int)-1) * 713520001541976070282815733760000 < (-175671401419353659720496448963853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477775840964316734124737609859071 rfl
  have hInt84 : (-175671401419353659720496448963853 : Int) * 1099511627776 ≤ (-270704042088 : Int) * 713520001541976070282815733760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235744160577659336158078123900928 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P04AtanValue.hi))) = N3.frac (-270704042088) 1099511627776 := root129_rup_cert (-270704042088 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082P04.g.lo = N3.frac (-270704042109) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-270704042109 : Int) * 1099511627776 = (-270704042109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P04AtanValue.lo))) = q11EdgeS003G031082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082P04.g.hi = N3.frac (-33838005261) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-270704042088 : Int) * 137438953472 = (-33838005261 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P04AtanValue.hi))) = q11EdgeS003G031082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082P04.l.lo = N3.frac (1061711830955) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061711830955 : Int) * 2199023255552 = (1061711830955 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.lo) = q11EdgeS003G031082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082P04.l.hi = N3.frac (265427957745) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (265427957745 : Int) * 549755813888 = (265427957745 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P04LogValue.hi) = q11EdgeS003G031082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082P04.a.lo = N3.frac (1430661357817) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1430661357817 : Int) * 1099511627776 = (1430661357817 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082P04AtanValue.lo = q11EdgeS003G031082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082P04.a.hi = N3.frac (1430661357819) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1430661357819 : Int) * 1099511627776 = (1430661357819 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G031082P04AtanValue.hi = q11EdgeS003G031082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082P04_exact : edge (q11EdgeS003G031082X - pinnedEdge 4) q11EdgeS003G031082Y = q11EdgeS003G031082P04 := by
  rw [q11EdgeS003G031082P04U_exact]
  exact q11EdgeS003G031082P04AtU_exact

end Li2Lean.P0.Q11Data
end
