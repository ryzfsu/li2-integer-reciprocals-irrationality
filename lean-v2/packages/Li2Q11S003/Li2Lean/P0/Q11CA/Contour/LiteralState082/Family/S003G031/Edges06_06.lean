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
def q11EdgeS003G031082P06U : Rat := ((1702922302609286132721 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082P06LogArgument : Rat := ((3213838640249328914471700279010112026863841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082P06AtanArgument : Rat := ((1702922302609286132721 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082P06U_exact : q11EdgeS003G031082X - pinnedEdge 6 = q11EdgeS003G031082P06U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 32 - (32 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (1702922302609286132721 : Int) * 1297885322022877645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G031082X - pinnedEdge 6) = N3.frac (1702922302609286132721) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082P06U = N3.frac (1702922302609286132721) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1702922302609286132721 : Int) * 1297885322022877645000 = (1702922302609286132721 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X - pinnedEdge 6) = q11EdgeS003G031082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082P06LogArgument_exact : q11EdgeS003G031082P06U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082P06LogArgument := by
  have hBridge1 : q11EdgeS003G031082P06U = N3.frac (1702922302609286132721) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1702922302609286132721 : Int) * (1702922302609286132721 : Int) * (1684506309122428803295376766640746025000000 : Int) = (2899944368724113091791075279010112026863841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082P06U * q11EdgeS003G031082P06U) = N3.frac (2899944368724113091791075279010112026863841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06U ^ 2) = (q11EdgeS003G031082P06U * q11EdgeS003G031082P06U) := pow_two q11EdgeS003G031082P06U
  have hBridge8 : (q11EdgeS003G031082P06U ^ 2) = N3.frac (2899944368724113091791075279010112026863841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2899944368724113091791075279010112026863841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (3213838640249328914471700279010112026863841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082P06U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (3213838640249328914471700279010112026863841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082P06LogArgument = N3.frac (3213838640249328914471700279010112026863841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3213838640249328914471700279010112026863841 : Int) * 1684506309122428803295376766640746025000000 = (3213838640249328914471700279010112026863841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082P06U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082P06AtanArgument_exact : q11EdgeS003G031082P06U / q11EdgeS003G031082Y = q11EdgeS003G031082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G031082P06U = N3.frac (1702922302609286132721) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1702922302609286132721 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (1702922302609286132721 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082P06U / q11EdgeS003G031082Y) = N3.frac (1702922302609286132721) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082P06AtanArgument = N3.frac (1702922302609286132721) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1702922302609286132721 : Int) * 560262680825000000000 = (1702922302609286132721 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082P06U / q11EdgeS003G031082Y) = q11EdgeS003G031082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082P06LogK : Int := 1
def q11EdgeS003G031082P06LogDown : Rat := ((8194289199 : Rat) / 8589934592)
def q11EdgeS003G031082P06LogUp : Rat := ((1048869017473 : Rat) / 1099511627776)
def q11EdgeS003G031082P06LogY : Rat := ((-395645393 : Rat) / 16784223791)
theorem q11EdgeS003G031082P06LogK_exact : logRed q11EdgeS003G031082P06LogArgument = q11EdgeS003G031082P06LogK := by
  have hBridge1 : q11EdgeS003G031082P06LogArgument = N3.frac (3213838640249328914471700279010112026863841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (527916720342101406911304186600543364537761 : Int) * 3213838640249328914471700279010112026863841 + (-1007202612113121989302850208304991494884458 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082P06LogArgument.num = (3213838640249328914471700279010112026863841 : Int) ∧ q11EdgeS003G031082P06LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (527916720342101406911304186600543364537761) (-1007202612113121989302850208304991494884458) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3213838640249328914471700279010112026863841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3213838640249328914471700279010112026863841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3213838640249328914471700279010112026863841 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3213838640249328914471700279010112026863841 : Int) * 1 * (3369012618244857606590753533281492050000000 : Int) = (3213838640249328914471700279010112026863841 : Int) * 1684506309122428803295376766640746025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082P06LogArgument / pow2z (1 : Int)) = N3.frac (3213838640249328914471700279010112026863841) (3369012618244857606590753533281492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (3213838640249328914471700279010112026863841 : Int) * 3 ≤ (4 : Int) * 3369012618244857606590753533281492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3834534552231443682947913296095632119408477 rfl
  have hBridge42 : (q11EdgeS003G031082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3369012618244857606590753533281492050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3369012618244857606590753533281492049999999 rfl
  have hInt45 : (2 : Int) * 3369012618244857606590753533281492050000000 ≤ (3213838640249328914471700279010112026863841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2903490684258271530233593770467351980591523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G031082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3213838640249328914471700279010112026863841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G031082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G031082P06LogDown_exact : rdn (q11EdgeS003G031082P06LogArgument / pow2z q11EdgeS003G031082P06LogK) = q11EdgeS003G031082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P06LogArgument = N3.frac (3213838640249328914471700279010112026863841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3369012618244857606590753533281492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3213838640249328914471700279010112026863841 : Int) * 1 * (3369012618244857606590753533281492050000000 : Int) = (3213838640249328914471700279010112026863841 : Int) * 1684506309122428803295376766640746025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P06LogArgument / pow2z q11EdgeS003G031082P06LogK) = N3.frac (3213838640249328914471700279010112026863841) (3369012618244857606590753533281492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3369012618244857606590753533281492050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048869017472 : Int) * 3369012618244857606590753533281492050000000 ≤ (3213838640249328914471700279010112026863841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692086301013086807730622135497360625647616 rfl
  have hInt18 : (3213838640249328914471700279010112026863841 : Int) * 1099511627776 < ((1048869017472 : Int)+1) * 3369012618244857606590753533281492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2676926317231770798860131397784131424352383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082P06LogArgument / pow2z q11EdgeS003G031082P06LogK)) = N3.frac (1048869017472) 1099511627776 := root129_rdn_cert (1048869017472 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P06LogDown = N3.frac (8194289199) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048869017472 : Int) * 8589934592 = (8194289199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082P06LogArgument / pow2z q11EdgeS003G031082P06LogK)) = q11EdgeS003G031082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P06LogUp_exact : rup (q11EdgeS003G031082P06LogArgument / pow2z q11EdgeS003G031082P06LogK) = q11EdgeS003G031082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P06LogArgument = N3.frac (3213838640249328914471700279010112026863841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3369012618244857606590753533281492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3213838640249328914471700279010112026863841 : Int) * 1 * (3369012618244857606590753533281492050000000 : Int) = (3213838640249328914471700279010112026863841 : Int) * 1684506309122428803295376766640746025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P06LogArgument / pow2z q11EdgeS003G031082P06LogK) = N3.frac (3213838640249328914471700279010112026863841) (3369012618244857606590753533281492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3369012618244857606590753533281492050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048869017473 : Int)-1) * 3369012618244857606590753533281492050000000 < (3213838640249328914471700279010112026863841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692086301013086807730622135497360625647615 rfl
  have hInt18 : (3213838640249328914471700279010112026863841 : Int) * 1099511627776 ≤ (1048869017473 : Int) * 3369012618244857606590753533281492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2676926317231770798860131397784131424352384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082P06LogArgument / pow2z q11EdgeS003G031082P06LogK)) = N3.frac (1048869017473) 1099511627776 := root129_rup_cert (1048869017473 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P06LogUp = N3.frac (1048869017473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048869017473 : Int) * 1099511627776 = (1048869017473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082P06LogArgument / pow2z q11EdgeS003G031082P06LogK)) = q11EdgeS003G031082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P06LogY_exact : logCoordinate q11EdgeS003G031082P06LogDown = q11EdgeS003G031082P06LogY := by
  have hBridge1 : q11EdgeS003G031082P06LogDown = N3.frac (8194289199) (8589934592) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((8194289199 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-395645393 : Int) * 8589934592 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082P06LogDown - (1 : Rat)) = N3.frac (-395645393) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((8194289199 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (16784223791 : Int) * 8589934592 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082P06LogDown + (1 : Rat)) = N3.frac (16784223791) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-395645393 : Int) * 8589934592 * (16784223791 : Int) = (-395645393 : Int) * 8589934592 * (16784223791 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082P06LogDown - (1 : Rat)) / (q11EdgeS003G031082P06LogDown + (1 : Rat))) = N3.frac (-395645393) (16784223791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082P06LogDown = ((q11EdgeS003G031082P06LogDown - (1 : Rat)) / (q11EdgeS003G031082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082P06LogDown = N3.frac (-395645393) (16784223791) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt23 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-395645393 : Int) * 16784223791 = (-395645393 : Int) * 16784223791 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082P06LogDown = q11EdgeS003G031082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082P06LogH0 : Rat := ((558989471984699340242039826040512109474960459518181091044499377501692701290142179446792920689406307379268 : Rat) / 558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315)
def q11EdgeS003G031082P06LogH1 : Rat := ((661521885506814090284828311076892226513132552572203030004150144542472986584787218697 : Rat) / 1983903967373500153244994040316170994216131600355904499352979021586963257365547773115)
def q11EdgeS003G031082P06LogH2 : Rat := ((1409030943087112916101890337607809833154596495476403723276504608 : Rat) / 7042358391187442866383332111604775813741378441419628655532285915)
def q11EdgeS003G031082P06LogH3 : Rat := ((714554393533609236708955865339012219494765 : Rat) / 4999718990994004048005394085211641538482943)
def q11EdgeS003G031082P06LogH4 : Rat := ((281838242583917604412 : Rat) / 2535391514397333705129)
def q11EdgeS003G031082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P06LogP1 : Rat := ((156535277002124449 : Rat) / 281710168266370411681)
def q11EdgeS003G031082P06LogP2 : Rat := ((24503292946131831425379259283553601 : Rat) / 79360618904666730920720541035105421245761)
def q11EdgeS003G031082P06LogP3 : Rat := ((3835629748786948306885164005145700018888163164090849 : Rat) / 22356693305356961480582006703507224805528185528316281446134241)
def q11EdgeS003G031082P06LogP4 : Rat := ((600411365203953966987130838279525457601131630171584440725962640067201 : Rat) / 6298107832931746518238076318464034902273433651923506347152314354244327801160469121)
def q11EdgeS003G031082P06LogP5 : Rat := ((93985559367424639041975556006539564056396994821245794448515035348086437754405125097249 : Rat) / 1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401)
def q11EdgeS003G031082P06LogP6 : Rat := ((14712055569779428176673224193700770399009884176631324458334364103647855272159271111918432366580725540801 : Rat) / 499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081)
theorem q11EdgeS003G031082P06LogH6_exact : hsum (q11EdgeS003G031082P06LogY ^ 2) 6 0 = q11EdgeS003G031082P06LogH6 := by
  have hBridge1 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt2 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge6 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge8 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082P06LogH5_exact : hsum (q11EdgeS003G031082P06LogY ^ 2) 5 1 = q11EdgeS003G031082P06LogH5 := by
  have hBridge1 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt2 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge6 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge8 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156535277002124449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 281710168266370411681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH6)) = q11EdgeS003G031082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 5 0 q11EdgeS003G031082P06LogH6 q11EdgeS003G031082P06LogH5 q11EdgeS003G031082P06LogH6_exact hBridge32
theorem q11EdgeS003G031082P06LogH4_exact : hsum (q11EdgeS003G031082P06LogY ^ 2) 4 2 = q11EdgeS003G031082P06LogH4 := by
  have hBridge1 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt2 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge6 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge8 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P06LogH4 = N3.frac (281838242583917604412) (2535391514397333705129) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156535277002124449 : Int) * (1 : Int) * (281710168266370411681 : Int) = (14230479727465859 : Int) * 281710168266370411681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH5) = N3.frac (14230479727465859) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2535391514397333705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 281710168266370411681 + (14230479727465859 : Int) * 9) * (2535391514397333705129 : Int) = (281838242583917604412 : Int) * 9 * 281710168266370411681 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH5)) = N3.frac (281838242583917604412) (2535391514397333705129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2535391514397333705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2535391514397333705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281838242583917604412 : Int) * 2535391514397333705129 = (281838242583917604412 : Int) * 2535391514397333705129 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH5)) = q11EdgeS003G031082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 4 1 q11EdgeS003G031082P06LogH5 q11EdgeS003G031082P06LogH4 q11EdgeS003G031082P06LogH5_exact hBridge32
theorem q11EdgeS003G031082P06LogH3_exact : hsum (q11EdgeS003G031082P06LogY ^ 2) 3 3 = q11EdgeS003G031082P06LogH3 := by
  have hBridge1 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt2 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge6 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge8 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P06LogH3 = N3.frac (714554393533609236708955865339012219494765) (4999718990994004048005394085211641538482943) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P06LogH4 = N3.frac (281838242583917604412) (2535391514397333705129) := rfl
  have hInt19 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2535391514397333705129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (714245570142000578286484869315948791211849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156535277002124449 : Int) * (281838242583917604412 : Int) * (714245570142000578286484869315948791211849 : Int) = (44117627372665488924428003294775468988 : Int) * 281710168266370411681 * 2535391514397333705129 := rfl
  have hBridge23 : ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH4) = N3.frac (44117627372665488924428003294775468988) (714245570142000578286484869315948791211849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (714245570142000578286484869315948791211849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4999718990994004048005394085211641538482943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 714245570142000578286484869315948791211849 + (44117627372665488924428003294775468988 : Int) * 7) * (4999718990994004048005394085211641538482943 : Int) = (714554393533609236708955865339012219494765 : Int) * 7 * 714245570142000578286484869315948791211849 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH4)) = N3.frac (714554393533609236708955865339012219494765) (4999718990994004048005394085211641538482943) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4999718990994004048005394085211641538482943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4999718990994004048005394085211641538482943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (714554393533609236708955865339012219494765 : Int) * 4999718990994004048005394085211641538482943 = (714554393533609236708955865339012219494765 : Int) * 4999718990994004048005394085211641538482943 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH4)) = q11EdgeS003G031082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 3 2 q11EdgeS003G031082P06LogH4 q11EdgeS003G031082P06LogH3 q11EdgeS003G031082P06LogH4_exact hBridge32
theorem q11EdgeS003G031082P06LogH2_exact : hsum (q11EdgeS003G031082P06LogY ^ 2) 2 4 = q11EdgeS003G031082P06LogH2 := by
  have hBridge1 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt2 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge6 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge8 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P06LogH2 = N3.frac (1409030943087112916101890337607809833154596495476403723276504608) (7042358391187442866383332111604775813741378441419628655532285915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P06LogH3 = N3.frac (714554393533609236708955865339012219494765) (4999718990994004048005394085211641538482943) := rfl
  have hInt19 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4999718990994004048005394085211641538482943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1408471678237488573276666422320955162748275688283925731106457183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156535277002124449 : Int) * (714554393533609236708955865339012219494765 : Int) * (1408471678237488573276666422320955162748275688283925731106457183 : Int) = (111852969924868565044783057370934081264161438495598434009485 : Int) * 281710168266370411681 * 4999718990994004048005394085211641538482943 := rfl
  have hBridge23 : ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH3) = N3.frac (111852969924868565044783057370934081264161438495598434009485) (1408471678237488573276666422320955162748275688283925731106457183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1408471678237488573276666422320955162748275688283925731106457183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7042358391187442866383332111604775813741378441419628655532285915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1408471678237488573276666422320955162748275688283925731106457183 + (111852969924868565044783057370934081264161438495598434009485 : Int) * 5) * (7042358391187442866383332111604775813741378441419628655532285915 : Int) = (1409030943087112916101890337607809833154596495476403723276504608 : Int) * 5 * 1408471678237488573276666422320955162748275688283925731106457183 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH3)) = N3.frac (1409030943087112916101890337607809833154596495476403723276504608) (7042358391187442866383332111604775813741378441419628655532285915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7042358391187442866383332111604775813741378441419628655532285915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7042358391187442866383332111604775813741378441419628655532285915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1409030943087112916101890337607809833154596495476403723276504608 : Int) * 7042358391187442866383332111604775813741378441419628655532285915 = (1409030943087112916101890337607809833154596495476403723276504608 : Int) * 7042358391187442866383332111604775813741378441419628655532285915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH3)) = q11EdgeS003G031082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 2 3 q11EdgeS003G031082P06LogH3 q11EdgeS003G031082P06LogH2 q11EdgeS003G031082P06LogH3_exact hBridge32
theorem q11EdgeS003G031082P06LogH1_exact : hsum (q11EdgeS003G031082P06LogY ^ 2) 1 5 = q11EdgeS003G031082P06LogH1 := by
  have hBridge1 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt2 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge6 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge8 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P06LogH1 = N3.frac (661521885506814090284828311076892226513132552572203030004150144542472986584787218697) (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P06LogH2 = N3.frac (1409030943087112916101890337607809833154596495476403723276504608) (7042358391187442866383332111604775813741378441419628655532285915) := rfl
  have hInt19 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7042358391187442866383332111604775813741378441419628655532285915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156535277002124449 : Int) * (1409030943087112916101890337607809833154596495476403723276504608 : Int) * (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 : Int) = (220563048980705869830297638168561774422019120234863553157137346818567462937960992 : Int) * 281710168266370411681 * 7042358391187442866383332111604775813741378441419628655532285915 := rfl
  have hBridge23 : ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH2) = N3.frac (220563048980705869830297638168561774422019120234863553157137346818567462937960992) (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 + (220563048980705869830297638168561774422019120234863553157137346818567462937960992 : Int) * 3) * (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 : Int) = (661521885506814090284828311076892226513132552572203030004150144542472986584787218697 : Int) * 3 * 1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH2)) = N3.frac (661521885506814090284828311076892226513132552572203030004150144542472986584787218697) (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (661521885506814090284828311076892226513132552572203030004150144542472986584787218697 : Int) * 1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 = (661521885506814090284828311076892226513132552572203030004150144542472986584787218697 : Int) * 1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH2)) = q11EdgeS003G031082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 1 4 q11EdgeS003G031082P06LogH2 q11EdgeS003G031082P06LogH1 q11EdgeS003G031082P06LogH2_exact hBridge32
theorem q11EdgeS003G031082P06LogH0_exact : hsum (q11EdgeS003G031082P06LogY ^ 2) 0 6 = q11EdgeS003G031082P06LogH0 := by
  have hBridge1 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt2 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge6 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge8 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P06LogH0 = N3.frac (558989471984699340242039826040512109474960459518181091044499377501692701290142179446792920689406307379268) (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P06LogH1 = N3.frac (661521885506814090284828311076892226513132552572203030004150144542472986584787218697) (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115) := rfl
  have hInt19 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156535277002124449 : Int) * (661521885506814090284828311076892226513132552572203030004150144542472986584787218697 : Int) * (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 : Int) = (103551511590776798518381674259155006197018940868330461740118418180435333990490063458671538690973622953 : Int) * 281710168266370411681 * 1983903967373500153244994040316170994216131600355904499352979021586963257365547773115 := rfl
  have hBridge23 : ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH1) = N3.frac (103551511590776798518381674259155006197018940868330461740118418180435333990490063458671538690973622953) (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 + (103551511590776798518381674259155006197018940868330461740118418180435333990490063458671538690973622953 : Int) * 1) * (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 : Int) = (558989471984699340242039826040512109474960459518181091044499377501692701290142179446792920689406307379268 : Int) * 1 * 558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH1)) = N3.frac (558989471984699340242039826040512109474960459518181091044499377501692701290142179446792920689406307379268) (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (558989471984699340242039826040512109474960459518181091044499377501692701290142179446792920689406307379268 : Int) * 558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 = (558989471984699340242039826040512109474960459518181091044499377501692701290142179446792920689406307379268 : Int) * 558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P06LogY ^ 2) * q11EdgeS003G031082P06LogH1)) = q11EdgeS003G031082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 0 5 q11EdgeS003G031082P06LogH1 q11EdgeS003G031082P06LogH0 q11EdgeS003G031082P06LogH1_exact hBridge32
theorem q11EdgeS003G031082P06LogP0_exact : (q11EdgeS003G031082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P06LogP0 := by
  have hBridge1 : q11EdgeS003G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082P06LogP1_exact : (q11EdgeS003G031082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P06LogP1 := by
  have hBridge1 : q11EdgeS003G031082P06LogP1 = N3.frac (156535277002124449) (281710168266370411681) := rfl
  have hBridge2 : q11EdgeS003G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt4 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge8 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge10 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (156535277002124449 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 1 * 281710168266370411681 := rfl
  have hBridge15 : (q11EdgeS003G031082P06LogP0 * (q11EdgeS003G031082P06LogY ^ 2)) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156535277002124449 : Int) * 281710168266370411681 = (156535277002124449 : Int) * 281710168266370411681 := rfl
  have hBridge19 : (q11EdgeS003G031082P06LogP0 * (q11EdgeS003G031082P06LogY ^ 2)) = q11EdgeS003G031082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 0 q11EdgeS003G031082P06LogP0 q11EdgeS003G031082P06LogP1 q11EdgeS003G031082P06LogP0_exact hBridge19
theorem q11EdgeS003G031082P06LogP2_exact : (q11EdgeS003G031082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P06LogP2 := by
  have hBridge1 : q11EdgeS003G031082P06LogP2 = N3.frac (24503292946131831425379259283553601) (79360618904666730920720541035105421245761) := rfl
  have hBridge2 : q11EdgeS003G031082P06LogP1 = N3.frac (156535277002124449) (281710168266370411681) := rfl
  have hBridge3 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt4 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge8 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge10 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge9.trans hBridge8
  have hInt11 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79360618904666730920720541035105421245761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156535277002124449 : Int) * (156535277002124449 : Int) * (79360618904666730920720541035105421245761 : Int) = (24503292946131831425379259283553601 : Int) * 281710168266370411681 * 281710168266370411681 := rfl
  have hBridge15 : (q11EdgeS003G031082P06LogP1 * (q11EdgeS003G031082P06LogY ^ 2)) = N3.frac (24503292946131831425379259283553601) (79360618904666730920720541035105421245761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79360618904666730920720541035105421245761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79360618904666730920720541035105421245761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24503292946131831425379259283553601 : Int) * 79360618904666730920720541035105421245761 = (24503292946131831425379259283553601 : Int) * 79360618904666730920720541035105421245761 := rfl
  have hBridge19 : (q11EdgeS003G031082P06LogP1 * (q11EdgeS003G031082P06LogY ^ 2)) = q11EdgeS003G031082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 1 q11EdgeS003G031082P06LogP1 q11EdgeS003G031082P06LogP2 q11EdgeS003G031082P06LogP1_exact hBridge19
theorem q11EdgeS003G031082P06LogP3_exact : (q11EdgeS003G031082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P06LogP3 := by
  have hBridge1 : q11EdgeS003G031082P06LogP3 = N3.frac (3835629748786948306885164005145700018888163164090849) (22356693305356961480582006703507224805528185528316281446134241) := rfl
  have hBridge2 : q11EdgeS003G031082P06LogP2 = N3.frac (24503292946131831425379259283553601) (79360618904666730920720541035105421245761) := rfl
  have hBridge3 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt4 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge8 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge10 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge9.trans hBridge8
  have hInt11 : (79360618904666730920720541035105421245761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22356693305356961480582006703507224805528185528316281446134241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24503292946131831425379259283553601 : Int) * (156535277002124449 : Int) * (22356693305356961480582006703507224805528185528316281446134241 : Int) = (3835629748786948306885164005145700018888163164090849 : Int) * 79360618904666730920720541035105421245761 * 281710168266370411681 := rfl
  have hBridge15 : (q11EdgeS003G031082P06LogP2 * (q11EdgeS003G031082P06LogY ^ 2)) = N3.frac (3835629748786948306885164005145700018888163164090849) (22356693305356961480582006703507224805528185528316281446134241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22356693305356961480582006703507224805528185528316281446134241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22356693305356961480582006703507224805528185528316281446134241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3835629748786948306885164005145700018888163164090849 : Int) * 22356693305356961480582006703507224805528185528316281446134241 = (3835629748786948306885164005145700018888163164090849 : Int) * 22356693305356961480582006703507224805528185528316281446134241 := rfl
  have hBridge19 : (q11EdgeS003G031082P06LogP2 * (q11EdgeS003G031082P06LogY ^ 2)) = q11EdgeS003G031082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 2 q11EdgeS003G031082P06LogP2 q11EdgeS003G031082P06LogP3 q11EdgeS003G031082P06LogP2_exact hBridge19
theorem q11EdgeS003G031082P06LogP4_exact : (q11EdgeS003G031082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P06LogP4 := by
  have hBridge1 : q11EdgeS003G031082P06LogP4 = N3.frac (600411365203953966987130838279525457601131630171584440725962640067201) (6298107832931746518238076318464034902273433651923506347152314354244327801160469121) := rfl
  have hBridge2 : q11EdgeS003G031082P06LogP3 = N3.frac (3835629748786948306885164005145700018888163164090849) (22356693305356961480582006703507224805528185528316281446134241) := rfl
  have hBridge3 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt4 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge8 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge10 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge9.trans hBridge8
  have hInt11 : (22356693305356961480582006703507224805528185528316281446134241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6298107832931746518238076318464034902273433651923506347152314354244327801160469121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3835629748786948306885164005145700018888163164090849 : Int) * (156535277002124449 : Int) * (6298107832931746518238076318464034902273433651923506347152314354244327801160469121 : Int) = (600411365203953966987130838279525457601131630171584440725962640067201 : Int) * 22356693305356961480582006703507224805528185528316281446134241 * 281710168266370411681 := rfl
  have hBridge15 : (q11EdgeS003G031082P06LogP3 * (q11EdgeS003G031082P06LogY ^ 2)) = N3.frac (600411365203953966987130838279525457601131630171584440725962640067201) (6298107832931746518238076318464034902273433651923506347152314354244327801160469121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6298107832931746518238076318464034902273433651923506347152314354244327801160469121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6298107832931746518238076318464034902273433651923506347152314354244327801160469121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (600411365203953966987130838279525457601131630171584440725962640067201 : Int) * 6298107832931746518238076318464034902273433651923506347152314354244327801160469121 = (600411365203953966987130838279525457601131630171584440725962640067201 : Int) * 6298107832931746518238076318464034902273433651923506347152314354244327801160469121 := rfl
  have hBridge19 : (q11EdgeS003G031082P06LogP3 * (q11EdgeS003G031082P06LogY ^ 2)) = q11EdgeS003G031082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 3 q11EdgeS003G031082P06LogP3 q11EdgeS003G031082P06LogP4 q11EdgeS003G031082P06LogP3_exact hBridge19
theorem q11EdgeS003G031082P06LogP5_exact : (q11EdgeS003G031082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P06LogP5 := by
  have hBridge1 : q11EdgeS003G031082P06LogP5 = N3.frac (93985559367424639041975556006539564056396994821245794448515035348086437754405125097249) (1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401) := rfl
  have hBridge2 : q11EdgeS003G031082P06LogP4 = N3.frac (600411365203953966987130838279525457601131630171584440725962640067201) (6298107832931746518238076318464034902273433651923506347152314354244327801160469121) := rfl
  have hBridge3 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt4 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge8 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge10 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge9.trans hBridge8
  have hInt11 : (6298107832931746518238076318464034902273433651923506347152314354244327801160469121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (600411365203953966987130838279525457601131630171584440725962640067201 : Int) * (156535277002124449 : Int) * (1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401 : Int) = (93985559367424639041975556006539564056396994821245794448515035348086437754405125097249 : Int) * 6298107832931746518238076318464034902273433651923506347152314354244327801160469121 * 281710168266370411681 := rfl
  have hBridge15 : (q11EdgeS003G031082P06LogP4 * (q11EdgeS003G031082P06LogY ^ 2)) = N3.frac (93985559367424639041975556006539564056396994821245794448515035348086437754405125097249) (1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93985559367424639041975556006539564056396994821245794448515035348086437754405125097249 : Int) * 1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401 = (93985559367424639041975556006539564056396994821245794448515035348086437754405125097249 : Int) * 1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401 := rfl
  have hBridge19 : (q11EdgeS003G031082P06LogP4 * (q11EdgeS003G031082P06LogY ^ 2)) = q11EdgeS003G031082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 4 q11EdgeS003G031082P06LogP4 q11EdgeS003G031082P06LogP5 q11EdgeS003G031082P06LogP4_exact hBridge19
theorem q11EdgeS003G031082P06LogP6_exact : (q11EdgeS003G031082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P06LogP6 := by
  have hBridge1 : q11EdgeS003G031082P06LogP6 = N3.frac (14712055569779428176673224193700770399009884176631324458334364103647855272159271111918432366580725540801) (499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081) := rfl
  have hBridge2 : q11EdgeS003G031082P06LogP5 = N3.frac (93985559367424639041975556006539564056396994821245794448515035348086437754405125097249) (1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401) := rfl
  have hBridge3 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hInt4 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge8 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge10 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge9.trans hBridge8
  have hInt11 : (1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93985559367424639041975556006539564056396994821245794448515035348086437754405125097249 : Int) * (156535277002124449 : Int) * (499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081 : Int) = (14712055569779428176673224193700770399009884176631324458334364103647855272159271111918432366580725540801 : Int) * 1774241017374947820455623632908739537996074414531151620897648441534959574463973617089949997303858202401 * 281710168266370411681 := rfl
  have hBridge15 : (q11EdgeS003G031082P06LogP5 * (q11EdgeS003G031082P06LogY ^ 2)) = N3.frac (14712055569779428176673224193700770399009884176631324458334364103647855272159271111918432366580725540801) (499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14712055569779428176673224193700770399009884176631324458334364103647855272159271111918432366580725540801 : Int) * 499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081 = (14712055569779428176673224193700770399009884176631324458334364103647855272159271111918432366580725540801 : Int) * 499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081 := rfl
  have hBridge19 : (q11EdgeS003G031082P06LogP5 * (q11EdgeS003G031082P06LogY ^ 2)) = q11EdgeS003G031082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06LogY ^ 2) 5 q11EdgeS003G031082P06LogP5 q11EdgeS003G031082P06LogP6 q11EdgeS003G031082P06LogP5_exact hBridge19
def q11EdgeS003G031082P06LogPositive : QI := ⟨((177569349845 : Rat) / 274877906944), ((355138699691 : Rat) / 549755813888)⟩
theorem q11EdgeS003G031082P06LogPositive_exact : logPos q11EdgeS003G031082P06LogArgument q11EdgeS003G031082P06LogK = q11EdgeS003G031082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082P06LogArgument q11EdgeS003G031082P06LogK q11EdgeS003G031082P06LogDown q11EdgeS003G031082P06LogUp q11EdgeS003G031082P06LogY q11EdgeS003G031082P06LogH0 q11EdgeS003G031082P06LogP6 q11EdgeS003G031082P06LogPositive
    q11EdgeS003G031082P06LogDown_exact q11EdgeS003G031082P06LogUp_exact q11EdgeS003G031082P06LogY_exact q11EdgeS003G031082P06LogH0_exact q11EdgeS003G031082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P06LogDown = N3.frac (8194289199) (8589934592) := rfl
  have hBridge5 : q11EdgeS003G031082P06LogUp = N3.frac (1048869017473) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P06LogY = N3.frac (-395645393) (16784223791) := rfl
  have hBridge7 : q11EdgeS003G031082P06LogH0 = N3.frac (558989471984699340242039826040512109474960459518181091044499377501692701290142179446792920689406307379268) (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315) := rfl
  have hBridge8 : q11EdgeS003G031082P06LogP6 = N3.frac (14712055569779428176673224193700770399009884176631324458334364103647855272159271111918432366580725540801) (499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt11 : (0 : Int) * 8589934592 < (8194289199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8194289198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (16784223791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16784223790 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-395645393 : Int) * 1 < (0 : Int) * 16784223791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395645392 rfl
  have hBridge16 : q11EdgeS003G031082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G031082P06LogY) = N3.frac (395645393) (16784223791) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-395645393) (16784223791))
  have hInt18 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-395645393 : Int) * (558989471984699340242039826040512109474960459518181091044499377501692701290142179446792920689406307379268 : Int) * (9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 : Int) = (-221161609326248860456902562095450047474479754665531348411469736699912566967169909613102907695777989419749287912324 : Int) * 16784223791 * 558885920473108563443521444366252954468763440577312760582759259083512265956151689383334249150715333756315 := rfl
  have hBridge22 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0) = N3.frac (-221161609326248860456902562095450047474479754665531348411469736699912566967169909613102907695777989419749287912324) (9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-221161609326248860456902562095450047474479754665531348411469736699912566967169909613102907695777989419749287912324 : Int) * (9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 : Int) = (-442323218652497720913805124190900094948959509331062696822939473399825133934339819226205815391555978839498575824648 : Int) * 1 * 9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) = N3.frac (-442323218652497720913805124190900094948959509331062696822939473399825133934339819226205815391555978839498575824648) (9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8389119865073742438349898142119969117242122210757852741403636210011801357797663201711885356097424255781010784130088334680750763113071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (395645393 : Int) * (14712055569779428176673224193700770399009884176631324458334364103647855272159271111918432366580725540801 : Int) * (8389119865073742438349898142119969117242122210757852741403636210011801357797663201711885356097424255781010784130088334680750763113071 : Int) = (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793 : Int) * 16784223791 * 499821735549792779711268695042149484006610276896888447917122759127288697731929759021638712139442079236097262791202992646081 := rfl
  have hBridge32 : ((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) = N3.frac (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793) (8389119865073742438349898142119969117242122210757852741403636210011801357797663201711885356097424255781010784130088334680750763113071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (16784223791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-395645393 : Int) * (-395645393 : Int) * (281710168266370411681 : Int) = (156535277002124449 : Int) * 16784223791 * 16784223791 := rfl
  have hBridge37 : (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) = N3.frac (156535277002124449) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G031082P06LogY ^ 2) = (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogY) := pow_two q11EdgeS003G031082P06LogY
  have hBridge39 : (q11EdgeS003G031082P06LogY ^ 2) = N3.frac (156535277002124449) (281710168266370411681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 281710168266370411681 - (156535277002124449 : Int) * 1) * (281710168266370411681 : Int) = (281553632989368287232 : Int) * 1 * 281710168266370411681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2)) = N3.frac (281553632989368287232) (281710168266370411681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8389119865073742438349898142119969117242122210757852741403636210011801357797663201711885356097424255781010784130088334680750763113071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (281710168266370411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8384458360627649259714743798274929031692997432113255992125881647098437764283900924093574292835261714835953364940928656417085101965312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (281553632989368287232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793 : Int) * 281710168266370411681 * (8384458360627649259714743798274929031692997432113255992125881647098437764283900924093574292835261714835953364940928656417085101965312 : Int) = (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793 : Int) * 8389119865073742438349898142119969117242122210757852741403636210011801357797663201711885356097424255781010784130088334680750763113071 * (281553632989368287232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))) = N3.frac (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793) (8384458360627649259714743798274929031692997432113255992125881647098437764283900924093574292835261714835953364940928656417085101965312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8384458360627649259714743798274929031692997432113255992125881647098437764283900924093574292835261714835953364940928656417085101965312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4192229180313824629857371899137464515846498716056627996062940823549218882141950462046787146417630857417976682470464328208542550982656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793 : Int) * (4192229180313824629857371899137464515846498716056627996062940823549218882141950462046787146417630857417976682470464328208542550982656 : Int) = (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793 : Int) * 1 * 8384458360627649259714743798274929031692997432113255992125881647098437764283900924093574292835261714835953364940928656417085101965312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2)))) = N3.frac (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793) (4192229180313824629857371899137464515846498716056627996062940823549218882141950462046787146417630857417976682470464328208542550982656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G031082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G031082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G031082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048869017473 : Int) * 8589934592 - (8194289199 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge71 : (q11EdgeS003G031082P06LogUp - q11EdgeS003G031082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048869017472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8194289199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 8589934592 * (1048869017472 : Int) = (1 : Int) * 1099511627776 * (8194289199 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G031082P06LogUp - q11EdgeS003G031082P06LogDown) / q11EdgeS003G031082P06LogDown) = N3.frac (1) (1048869017472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4192229180313824629857371899137464515846498716056627996062940823549218882141950462046787146417630857417976682470464328208542550982656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-442323218652497720913805124190900094948959509331062696822939473399825133934339819226205815391555978839498575824648 : Int) * 4192229180313824629857371899137464515846498716056627996062940823549218882141950462046787146417630857417976682470464328208542550982656 - (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793 : Int) * 9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165) * (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 : Int) = (-20756284861193574073306395618385355633448937746825660342970847082775628651931435938222659985356833747894809308573570630874157285427321 : Int) * 9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 * 4192229180313824629857371899137464515846498716056627996062940823549218882141950462046787146417630857417976682470464328208542550982656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))))) = N3.frac (-20756284861193574073306395618385355633448937746825660342970847082775628651931435938222659985356833747894809308573570630874157285427321) (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G031082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20756284861193574073306395618385355633448937746825660342970847082775628651931435938222659985356833747894809308573570630874157285427321 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880) * (41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 : Int) = (27118306921134045487602396898498659020643679840708556628606003466189839991758277937437889940472116958612955950274235978329062537756498404396128672471 : Int) * 440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))))) + ((q11EdgeS003G031082P06LogK : Rat) * L2.lo)) = N3.frac (27118306921134045487602396898498659020643679840708556628606003466189839991758277937437889940472116958612955950274235978329062537756498404396128672471) (41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4192229180313824629857371899137464515846498716056627996062940823549218882141950462046787146417630857417976682470464328208542550982656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-442323218652497720913805124190900094948959509331062696822939473399825133934339819226205815391555978839498575824648 : Int) * 4192229180313824629857371899137464515846498716056627996062940823549218882141950462046787146417630857417976682470464328208542550982656 + (5820757007743220784275151218693849428919032435947781781428211611192848432760576777668515157619751222815349179793 : Int) * 9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165) * (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 : Int) = (-20756284861193574072084036646759279268751155990899951962897850271226594477831511499872161814477112624584421125473422874082933957670791 : Int) * 9380466362859682726274585511350745755918659105688747611021034980735019430101560547752600823500557849501247619490165 * 4192229180313824629857371899137464515846498716056627996062940823549218882141950462046787146417630857417976682470464328208542550982656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))))) = N3.frac (-20756284861193574072084036646759279268751155990899951962897850271226594477831511499872161814477112624584421125473422874082933957670791) (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048869017472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20756284861193574072084036646759279268751155990899951962897850271226594477831511499872161814477112624584421125473422874082933957670791 : Int) * 1048869017472 + (1 : Int) * 440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880) * (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 : Int) = (-20756284860773899111149553247318805678259417555411603636907165078054370786057252140557466392485849428377363165042548411198474469455751 : Int) * 440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 * 1048869017472 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))))) + ((q11EdgeS003G031082P06LogUp - q11EdgeS003G031082P06LogDown) / q11EdgeS003G031082P06LogDown)) = N3.frac (-20756284860773899111149553247318805678259417555411603636907165078054370786057252140557466392485849428377363165042548411198474469455751) (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G031082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20756284860773899111149553247318805678259417555411603636907165078054370786057252140557466392485849428377363165042548411198474469455751 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880) * (41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 : Int) = (27118306921174068810909150670757370028841897637112774394435811164430807151550299935284289397974090026662611749558682070906478992799429842314018932009 : Int) * 440184063932951586135024049409433774163882365185945939586608786472667982624904798514912650373851240028887551659398754461896967853178880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))))) + ((q11EdgeS003G031082P06LogUp - q11EdgeS003G031082P06LogDown) / q11EdgeS003G031082P06LogDown)) + ((q11EdgeS003G031082P06LogK : Rat) * L2.hi)) = N3.frac (27118306921174068810909150670757370028841897637112774394435811164430807151550299935284289397974090026662611749558682070906478992799429842314018932009) (41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (710277399380 : Int) * 41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 ≤ (27118306921134045487602396898498659020643679840708556628606003466189839991758277937437889940472116958612955950274235978329062537756498404396128672471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21443300016346021834416154025372075963225373538059343468358952349933065488606949345645809091223230380244964666791629098259358299534150981335170154496 rfl
  have hInt115 : (27118306921134045487602396898498659020643679840708556628606003466189839991758277937437889940472116958612955950274235978329062537756498404396128672471 : Int) * 1099511627776 < ((710277399380 : Int)+1) * 41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20535923610072243139703418557772471896336772189665298292143747165664085564335784277373662112948068603222857566351104901173869988465849018664829845503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))))) + ((q11EdgeS003G031082P06LogK : Rat) * L2.lo))) = N3.frac (710277399380) 1099511627776 := root129_rdn_cert (710277399380 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((710277399382 : Int)-1) * 41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 < (27118306921174068810909150670757370028841897637112774394435811164430807151550299935284289397974090026662611749558682070906478992799429842314018932009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23470185747941715970900314261820058290236463189844555381837866585821518906158449661344080670041796864536801721966852879727199279397958477696659881983 rfl
  have hInt119 : (27118306921174068810909150670757370028841897637112774394435811164430807151550299935284289397974090026662611749558682070906478992799429842314018932009 : Int) * 1099511627776 ≤ (710277399382 : Int) * 41979223626418264974119572583144547859562145727724641760502699515597151052942733623019471204171298983467822233142733999433228288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18509037878476549003219258321324489569325682537880086378664832929775632146784283961675390534129502118931020511175881119706029008602041522303340118016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))))) + ((q11EdgeS003G031082P06LogUp - q11EdgeS003G031082P06LogDown) / q11EdgeS003G031082P06LogDown)) + ((q11EdgeS003G031082P06LogK : Rat) * L2.hi))) = N3.frac (710277399382) 1099511627776 := root129_rup_cert (710277399382 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G031082P06LogPositive.lo = N3.frac (177569349845) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G031082P06LogPositive.hi = N3.frac (355138699691) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (710277399380 : Int) * 274877906944 = (177569349845 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))))) + ((q11EdgeS003G031082P06LogK : Rat) * L2.lo))) = q11EdgeS003G031082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (710277399382 : Int) * 549755813888 = (355138699691 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G031082P06LogY * q11EdgeS003G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P06LogY) * q11EdgeS003G031082P06LogP6) / ((1 : Rat) - (q11EdgeS003G031082P06LogY ^ 2))))) + ((q11EdgeS003G031082P06LogUp - q11EdgeS003G031082P06LogDown) / q11EdgeS003G031082P06LogDown)) + ((q11EdgeS003G031082P06LogK : Rat) * L2.hi))) = q11EdgeS003G031082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G031082P06LogValue : QI := ⟨((177569349845 : Rat) / 274877906944), ((355138699691 : Rat) / 549755813888)⟩
theorem q11EdgeS003G031082P06LogValue_exact : logI q11EdgeS003G031082P06LogArgument = q11EdgeS003G031082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082P06LogArgument q11EdgeS003G031082P06LogK q11EdgeS003G031082P06LogPositive q11EdgeS003G031082P06LogValue q11EdgeS003G031082P06LogK_exact q11EdgeS003G031082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P06LogArgument = N3.frac (3213838640249328914471700279010112026863841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (3213838640249328914471700279010112026863841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3213838640249328914471700279010112026863840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P06LogPositive.lo = N3.frac (177569349845) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G031082P06LogPositive.hi = N3.frac (355138699691) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G031082P06LogValue.lo = N3.frac (177569349845) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G031082P06LogValue.hi = N3.frac (355138699691) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (177569349845 : Int) * 274877906944 = (177569349845 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G031082P06LogPositive.lo = q11EdgeS003G031082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (355138699691 : Int) * 549755813888 = (355138699691 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G031082P06LogPositive.hi = q11EdgeS003G031082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082P06AtanMagnitude : Rat := ((1702922302609286132721 : Rat) / 560262680825000000000)
def q11EdgeS003G031082P06AtanReduced : Rat := ((560262680825000000000 : Rat) / 1702922302609286132721)
def q11EdgeS003G031082P06AtanRatio : Rat := ((538128420690713867279 : Rat) / 7371951891262144530884)
def q11EdgeS003G031082P06AtanDown : Rat := ((20065189807 : Rat) / 274877906944)
def q11EdgeS003G031082P06AtanUp : Rat := ((80260759229 : Rat) / 1099511627776)
def q11EdgeS003G031082P06AtanIndex : Nat := 1
theorem q11EdgeS003G031082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082P06AtanArgument = q11EdgeS003G031082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082P06AtanArgument = N3.frac (1702922302609286132721) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (1702922302609286132721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1702922302609286132721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082P06AtanMagnitude = N3.frac (1702922302609286132721) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1702922302609286132721 : Int) * 560262680825000000000 = (1702922302609286132721 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082P06AtanArgument = q11EdgeS003G031082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082P06AtanMagnitude = q11EdgeS003G031082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G031082P06AtanMagnitude = N3.frac (1702922302609286132721) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (1702922302609286132721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1142659621784286132720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (1702922302609286132721 : Int) = (560262680825000000000 : Int) * 1 * (1702922302609286132721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082P06AtanMagnitude) = N3.frac (560262680825000000000) (1702922302609286132721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082P06AtanReduced = N3.frac (560262680825000000000) (1702922302609286132721) := rfl
  have hInt14 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 1702922302609286132721 = (560262680825000000000 : Int) * 1702922302609286132721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082P06AtanMagnitude) = q11EdgeS003G031082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082P06AtanIndex_exact : atIdx q11EdgeS003G031082P06AtanReduced = q11EdgeS003G031082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G031082P06AtanReduced = N3.frac (560262680825000000000) (1702922302609286132721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1702922302609286132721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1702922302609286132720 rfl
  have hInt12 : (1 : Int) * 1702922302609286132721 ≤ (560262680825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2779179143990713867279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1702922302609286132721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1702922302609286132720 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (560262680825000000000 : Int) * 8 < (3 : Int) * 1702922302609286132721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626665461227858398162 rfl
  have hBridge25 : q11EdgeS003G031082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082P06AtanIndex]
theorem q11EdgeS003G031082P06AtanRatio_exact : (q11EdgeS003G031082P06AtanReduced - (q11EdgeS003G031082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082P06AtanReduced * ((q11EdgeS003G031082P06AtanIndex : Rat) / 4)) = q11EdgeS003G031082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G031082P06AtanReduced = N3.frac (560262680825000000000) (1702922302609286132721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6811689210437144530884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 4 - (1 : Int) * 1702922302609286132721) * (6811689210437144530884 : Int) = (538128420690713867279 : Int) * 1702922302609286132721 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082P06AtanReduced - ((q11EdgeS003G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (538128420690713867279) (6811689210437144530884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (1 : Int) * (1702922302609286132721 : Int) = (140065670206250000000 : Int) * 1702922302609286132721 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082P06AtanReduced * ((q11EdgeS003G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (140065670206250000000) (1702922302609286132721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1702922302609286132721 + (140065670206250000000 : Int) * 1) * (1702922302609286132721 : Int) = (1842987972815536132721 : Int) * 1 * 1702922302609286132721 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082P06AtanReduced * ((q11EdgeS003G031082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1842987972815536132721) (1702922302609286132721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6811689210437144530884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1702922302609286132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7371951891262144530884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1842987972815536132721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (538128420690713867279 : Int) * 1702922302609286132721 * (7371951891262144530884 : Int) = (538128420690713867279 : Int) * 6811689210437144530884 * (1842987972815536132721 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P06AtanReduced - ((q11EdgeS003G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P06AtanReduced * ((q11EdgeS003G031082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (538128420690713867279) (7371951891262144530884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082P06AtanRatio = N3.frac (538128420690713867279) (7371951891262144530884) := rfl
  have hInt35 : (7371951891262144530884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7371951891262144530884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (538128420690713867279 : Int) * 7371951891262144530884 = (538128420690713867279 : Int) * 7371951891262144530884 := rfl
  have hBridge38 : ((q11EdgeS003G031082P06AtanReduced - ((q11EdgeS003G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P06AtanReduced * ((q11EdgeS003G031082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082P06AtanDown_exact : rdn q11EdgeS003G031082P06AtanRatio = q11EdgeS003G031082P06AtanDown := by
  have hBridge1 : q11EdgeS003G031082P06AtanRatio = N3.frac (538128420690713867279) (7371951891262144530884) := rfl
  have hInt2 : 0 < (7371951891262144530884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80260759228 : Int) * 7371951891262144530884 ≤ (538128420690713867279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184703235171579943952 rfl
  have hInt4 : (538128420690713867279 : Int) * 1099511627776 < ((80260759228 : Int)+1) * 7371951891262144530884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6187248656090564586931 rfl
  have hBridge5 : (rdn q11EdgeS003G031082P06AtanRatio) = N3.frac (80260759228) 1099511627776 := root129_rdn_cert (80260759228 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80260759228 : Int) * 274877906944 = (20065189807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082P06AtanRatio) = q11EdgeS003G031082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082P06AtanUp_exact : rup q11EdgeS003G031082P06AtanRatio = q11EdgeS003G031082P06AtanUp := by
  have hBridge1 : q11EdgeS003G031082P06AtanRatio = N3.frac (538128420690713867279) (7371951891262144530884) := rfl
  have hInt2 : 0 < (7371951891262144530884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80260759229 : Int)-1) * 7371951891262144530884 < (538128420690713867279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184703235171579943951 rfl
  have hInt4 : (538128420690713867279 : Int) * 1099511627776 ≤ (80260759229 : Int) * 7371951891262144530884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6187248656090564586932 rfl
  have hBridge5 : (rup q11EdgeS003G031082P06AtanRatio) = N3.frac (80260759229) 1099511627776 := root129_rup_cert (80260759229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P06AtanUp = N3.frac (80260759229) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80260759229 : Int) * 1099511627776 = (80260759229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082P06AtanRatio) = q11EdgeS003G031082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082P06AtanH0 : Rat := ((8517889147765933026331367252075053702460483538946859615494110479827754085290278835248424259991682102161180638264188773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G031082P06AtanH1 : Rat := ((37524527510262537760193619072714374874576776795729906808193839362126146064073912090269130090683 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G031082P06AtanH2 : Rat := ((297798822324416764007837344641830708113180532288251895729594311521436453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G031082P06AtanH3 : Rat := ((562857920594912255030625096234039825499153168639 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G031082P06AtanH4 : Rat := ((827512994407139127335255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G031082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P06AtanP1 : Rat := ((402611841990936697249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G031082P06AtanP2 : Rat := ((162096295311334977969714588772756284168001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G031082P06AtanP3 : Rat := ((65261888035203411160194080092756488358845364323689618790529249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G031082P06AtanP4 : Rat := ((26275208953659517962524182602427449527807694907405938991874299718312312964792336001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G031082P06AtanP5 : Rat := ((10578710275529610994131145986440589786668079225861431407004873904911008946752345033674548496978420361249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G031082P06AtanP6 : Rat := ((4259114029919426153948352383866684217303132813614433629959248124218049083797653492029975857627409532861417878210257524504001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G031082P06AtanH6_exact : hsum (-q11EdgeS003G031082P06AtanDown ^ 2) 6 0 = q11EdgeS003G031082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge8 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (-402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082P06AtanH5_exact : hsum (-q11EdgeS003G031082P06AtanDown ^ 2) 5 1 = q11EdgeS003G031082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge8 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (-402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-402611841990936697249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH6)) = q11EdgeS003G031082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P06AtanDown ^ 2) 5 0 q11EdgeS003G031082P06AtanH6 q11EdgeS003G031082P06AtanH5 q11EdgeS003G031082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a779374a232207cf : q11EdgeS003G031082P06AtanH4 = N3.frac (827512994407139127335255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanH4_exact : hsum (-q11EdgeS003G031082P06AtanDown ^ 2) 4 2 = q11EdgeS003G031082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge8 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (-402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P06AtanH4 = N3.frac (827512994407139127335255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a779374a232207cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-402611841990936697249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-402611841990936697249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH5) = N3.frac (-402611841990936697249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-402611841990936697249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827512994407139127335255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH5)) = N3.frac (827512994407139127335255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827512994407139127335255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827512994407139127335255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH5)) = q11EdgeS003G031082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P06AtanDown ^ 2) 4 1 q11EdgeS003G031082P06AtanH5 q11EdgeS003G031082P06AtanH4 q11EdgeS003G031082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4342265579d3214 : q11EdgeS003G031082P06AtanH3 = N3.frac (562857920594912255030625096234039825499153168639) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanH3_exact : hsum (-q11EdgeS003G031082P06AtanDown ^ 2) 3 3 = q11EdgeS003G031082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge8 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (-402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P06AtanH3 = N3.frac (562857920594912255030625096234039825499153168639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4342265579d3214
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P06AtanH4 = N3.frac (827512994407139127335255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a779374a232207cf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-402611841990936697249 : Int) * (827512994407139127335255 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-333166530949693981208021095422892644059213495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH4) = N3.frac (-333166530949693981208021095422892644059213495) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-333166530949693981208021095422892644059213495 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562857920594912255030625096234039825499153168639 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH4)) = N3.frac (562857920594912255030625096234039825499153168639) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562857920594912255030625096234039825499153168639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562857920594912255030625096234039825499153168639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH4)) = q11EdgeS003G031082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P06AtanDown ^ 2) 3 2 q11EdgeS003G031082P06AtanH4 q11EdgeS003G031082P06AtanH3 q11EdgeS003G031082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00a095a75a1a6fb3 : q11EdgeS003G031082P06AtanH2 = N3.frac (297798822324416764007837344641830708113180532288251895729594311521436453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanH2_exact : hsum (-q11EdgeS003G031082P06AtanDown ^ 2) 2 4 = q11EdgeS003G031082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge8 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (-402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P06AtanH2 = N3.frac (297798822324416764007837344641830708113180532288251895729594311521436453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_00a095a75a1a6fb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P06AtanH3 = N3.frac (562857920594912255030625096234039825499153168639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4342265579d3214
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-402611841990936697249 : Int) * (562857920594912255030625096234039825499153168639 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-226613264189906007086103728608591359221625013775594388176503784374111 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH3) = N3.frac (-226613264189906007086103728608591359221625013775594388176503784374111) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-226613264189906007086103728608591359221625013775594388176503784374111 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297798822324416764007837344641830708113180532288251895729594311521436453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH3)) = N3.frac (297798822324416764007837344641830708113180532288251895729594311521436453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297798822324416764007837344641830708113180532288251895729594311521436453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297798822324416764007837344641830708113180532288251895729594311521436453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH3)) = q11EdgeS003G031082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P06AtanDown ^ 2) 2 3 q11EdgeS003G031082P06AtanH3 q11EdgeS003G031082P06AtanH2 q11EdgeS003G031082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_904bf7313a77cebd : q11EdgeS003G031082P06AtanH1 = N3.frac (37524527510262537760193619072714374874576776795729906808193839362126146064073912090269130090683) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanH1_exact : hsum (-q11EdgeS003G031082P06AtanDown ^ 2) 1 5 = q11EdgeS003G031082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge8 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (-402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P06AtanH1 = N3.frac (37524527510262537760193619072714374874576776795729906808193839362126146064073912090269130090683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_904bf7313a77cebd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P06AtanH2 = N3.frac (297798822324416764007837344641830708113180532288251895729594311521436453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_00a095a75a1a6fb3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-402611841990936697249 : Int) * (297798822324416764007837344641830708113180532288251895729594311521436453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-119897332398765114047257249090933541654359119216595103562036141942820355552550240000053417797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH2) = N3.frac (-119897332398765114047257249090933541654359119216595103562036141942820355552550240000053417797) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-119897332398765114047257249090933541654359119216595103562036141942820355552550240000053417797 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37524527510262537760193619072714374874576776795729906808193839362126146064073912090269130090683 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH2)) = N3.frac (37524527510262537760193619072714374874576776795729906808193839362126146064073912090269130090683) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37524527510262537760193619072714374874576776795729906808193839362126146064073912090269130090683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37524527510262537760193619072714374874576776795729906808193839362126146064073912090269130090683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH2)) = q11EdgeS003G031082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P06AtanDown ^ 2) 1 4 q11EdgeS003G031082P06AtanH2 q11EdgeS003G031082P06AtanH1 q11EdgeS003G031082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2c46f6dc4c267299 : q11EdgeS003G031082P06AtanH0 = N3.frac (8517889147765933026331367252075053702460483538946859615494110479827754085290278835248424259991682102161180638264188773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanH0_exact : hsum (-q11EdgeS003G031082P06AtanDown ^ 2) 0 6 = q11EdgeS003G031082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge8 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (-402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P06AtanH0 = N3.frac (8517889147765933026331367252075053702460483538946859615494110479827754085290278835248424259991682102161180638264188773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2c46f6dc4c267299
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P06AtanH1 = N3.frac (37524527510262537760193619072714374874576776795729906808193839362126146064073912090269130090683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_904bf7313a77cebd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-402611841990936697249 : Int) * (37524527510262537760193619072714374874576776795729906808193839362126146064073912090269130090683 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-15107819140746378077812369612297662202097496813313678533441810529210035849585837785977775831832441301004735886631067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH1) = N3.frac (-15107819140746378077812369612297662202097496813313678533441810529210035849585837785977775831832441301004735886631067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-15107819140746378077812369612297662202097496813313678533441810529210035849585837785977775831832441301004735886631067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8517889147765933026331367252075053702460483538946859615494110479827754085290278835248424259991682102161180638264188773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH1)) = N3.frac (8517889147765933026331367252075053702460483538946859615494110479827754085290278835248424259991682102161180638264188773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8517889147765933026331367252075053702460483538946859615494110479827754085290278835248424259991682102161180638264188773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8517889147765933026331367252075053702460483538946859615494110479827754085290278835248424259991682102161180638264188773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P06AtanDown ^ 2)) * q11EdgeS003G031082P06AtanH1)) = q11EdgeS003G031082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P06AtanDown ^ 2) 0 5 q11EdgeS003G031082P06AtanH1 q11EdgeS003G031082P06AtanH0 q11EdgeS003G031082P06AtanH1_exact hBridge33
theorem q11EdgeS003G031082P06AtanP0_exact : (q11EdgeS003G031082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b767d5360d1da711 : q11EdgeS003G031082P06AtanP1 = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanP1_exact : (q11EdgeS003G031082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G031082P06AtanP1 = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b767d5360d1da711
  have hBridge2 : q11EdgeS003G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge10 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (402611841990936697249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P06AtanP0 * (q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402611841990936697249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (402611841990936697249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P06AtanP0 * (q11EdgeS003G031082P06AtanDown ^ 2)) = q11EdgeS003G031082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06AtanDown ^ 2) 0 q11EdgeS003G031082P06AtanP0 q11EdgeS003G031082P06AtanP1 q11EdgeS003G031082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e8cac00a46ab6cd9 : q11EdgeS003G031082P06AtanP2 = N3.frac (162096295311334977969714588772756284168001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanP2_exact : (q11EdgeS003G031082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G031082P06AtanP2 = N3.frac (162096295311334977969714588772756284168001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e8cac00a46ab6cd9
  have hBridge2 : q11EdgeS003G031082P06AtanP1 = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b767d5360d1da711
  have hBridge3 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge10 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (402611841990936697249 : Int) * (402611841990936697249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (162096295311334977969714588772756284168001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P06AtanP1 * (q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (162096295311334977969714588772756284168001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162096295311334977969714588772756284168001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (162096295311334977969714588772756284168001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P06AtanP1 * (q11EdgeS003G031082P06AtanDown ^ 2)) = q11EdgeS003G031082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06AtanDown ^ 2) 1 q11EdgeS003G031082P06AtanP1 q11EdgeS003G031082P06AtanP2 q11EdgeS003G031082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_685bf3c2481d5428 : q11EdgeS003G031082P06AtanP3 = N3.frac (65261888035203411160194080092756488358845364323689618790529249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanP3_exact : (q11EdgeS003G031082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G031082P06AtanP3 = N3.frac (65261888035203411160194080092756488358845364323689618790529249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_685bf3c2481d5428
  have hBridge2 : q11EdgeS003G031082P06AtanP2 = N3.frac (162096295311334977969714588772756284168001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e8cac00a46ab6cd9
  have hBridge3 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge10 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162096295311334977969714588772756284168001 : Int) * (402611841990936697249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (65261888035203411160194080092756488358845364323689618790529249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P06AtanP2 * (q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (65261888035203411160194080092756488358845364323689618790529249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65261888035203411160194080092756488358845364323689618790529249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (65261888035203411160194080092756488358845364323689618790529249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P06AtanP2 * (q11EdgeS003G031082P06AtanDown ^ 2)) = q11EdgeS003G031082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06AtanDown ^ 2) 2 q11EdgeS003G031082P06AtanP2 q11EdgeS003G031082P06AtanP3 q11EdgeS003G031082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1af6f085e94dbffc : q11EdgeS003G031082P06AtanP4 = N3.frac (26275208953659517962524182602427449527807694907405938991874299718312312964792336001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanP4_exact : (q11EdgeS003G031082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G031082P06AtanP4 = N3.frac (26275208953659517962524182602427449527807694907405938991874299718312312964792336001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1af6f085e94dbffc
  have hBridge2 : q11EdgeS003G031082P06AtanP3 = N3.frac (65261888035203411160194080092756488358845364323689618790529249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_685bf3c2481d5428
  have hBridge3 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge10 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65261888035203411160194080092756488358845364323689618790529249 : Int) * (402611841990936697249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (26275208953659517962524182602427449527807694907405938991874299718312312964792336001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P06AtanP3 * (q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (26275208953659517962524182602427449527807694907405938991874299718312312964792336001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26275208953659517962524182602427449527807694907405938991874299718312312964792336001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (26275208953659517962524182602427449527807694907405938991874299718312312964792336001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P06AtanP3 * (q11EdgeS003G031082P06AtanDown ^ 2)) = q11EdgeS003G031082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06AtanDown ^ 2) 3 q11EdgeS003G031082P06AtanP3 q11EdgeS003G031082P06AtanP4 q11EdgeS003G031082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0a4734edeff42bac : q11EdgeS003G031082P06AtanP5 = N3.frac (10578710275529610994131145986440589786668079225861431407004873904911008946752345033674548496978420361249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanP5_exact : (q11EdgeS003G031082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G031082P06AtanP5 = N3.frac (10578710275529610994131145986440589786668079225861431407004873904911008946752345033674548496978420361249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a4734edeff42bac
  have hBridge2 : q11EdgeS003G031082P06AtanP4 = N3.frac (26275208953659517962524182602427449527807694907405938991874299718312312964792336001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1af6f085e94dbffc
  have hBridge3 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge10 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26275208953659517962524182602427449527807694907405938991874299718312312964792336001 : Int) * (402611841990936697249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (10578710275529610994131145986440589786668079225861431407004873904911008946752345033674548496978420361249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P06AtanP4 * (q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (10578710275529610994131145986440589786668079225861431407004873904911008946752345033674548496978420361249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10578710275529610994131145986440589786668079225861431407004873904911008946752345033674548496978420361249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (10578710275529610994131145986440589786668079225861431407004873904911008946752345033674548496978420361249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P06AtanP4 * (q11EdgeS003G031082P06AtanDown ^ 2)) = q11EdgeS003G031082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06AtanDown ^ 2) 4 q11EdgeS003G031082P06AtanP4 q11EdgeS003G031082P06AtanP5 q11EdgeS003G031082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0154922cc4e76e4d : q11EdgeS003G031082P06AtanP6 = N3.frac (4259114029919426153948352383866684217303132813614433629959248124218049083797653492029975857627409532861417878210257524504001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanP6_exact : (q11EdgeS003G031082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G031082P06AtanP6 = N3.frac (4259114029919426153948352383866684217303132813614433629959248124218049083797653492029975857627409532861417878210257524504001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0154922cc4e76e4d
  have hBridge2 : q11EdgeS003G031082P06AtanP5 = N3.frac (10578710275529610994131145986440589786668079225861431407004873904911008946752345033674548496978420361249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a4734edeff42bac
  have hBridge3 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20065189807 : Int) * (20065189807 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (402611841990936697249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P06AtanDown ^ 2) = (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanDown) := pow_two q11EdgeS003G031082P06AtanDown
  have hBridge10 : (q11EdgeS003G031082P06AtanDown ^ 2) = N3.frac (402611841990936697249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10578710275529610994131145986440589786668079225861431407004873904911008946752345033674548496978420361249 : Int) * (402611841990936697249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4259114029919426153948352383866684217303132813614433629959248124218049083797653492029975857627409532861417878210257524504001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P06AtanP5 * (q11EdgeS003G031082P06AtanDown ^ 2)) = N3.frac (4259114029919426153948352383866684217303132813614433629959248124218049083797653492029975857627409532861417878210257524504001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4259114029919426153948352383866684217303132813614433629959248124218049083797653492029975857627409532861417878210257524504001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4259114029919426153948352383866684217303132813614433629959248124218049083797653492029975857627409532861417878210257524504001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P06AtanP5 * (q11EdgeS003G031082P06AtanDown ^ 2)) = q11EdgeS003G031082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P06AtanDown ^ 2) 5 q11EdgeS003G031082P06AtanP5 q11EdgeS003G031082P06AtanP6 q11EdgeS003G031082P06AtanP5_exact hBridge19
def q11EdgeS003G031082P06AtanSeries : QI := ⟨((12913825885724562069726895778042144299670139644169570432896970531404303172200589473723593876642474534471364529650033458984145638811019877998786775353661 : Rat) / (3465 * 2 ^ 494)), ((12913825885885791381943977295201245406637605563337663876108634573814017558668191271948503229472697790257903066145408980228330094425323342990088339191491 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS003G031082P06AtanShifted : QI := ⟨((5372026516961115529192185262355413015341421559253604096211899133194924942315619306237448933731431817622226876802760893674998754023288744485094149012458881012526006957 : Rat) / (330448150634765625 * 2 ^ 494)), ((5372026516976491554637315452624917106492642988699605808430433823475630870708395742249389779265963117445271904171310224458907493530963040762165946373660086525198024019 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS003G031082P06AtanPositive : QI := ⟨((21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861 : Rat) / (330448150634765625 * 2 ^ 494)), ((21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS003G031082P06AtanValue : QI := ⟨((1377633281351 : Rat) / 1099511627776), ((1377633281353 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_036ad335ab042ce2 : q11EdgeS003G031082P06AtanSeries.lo = N3.frac (12913825885724562069726895778042144299670139644169570432896970531404303172200589473723593876642474534471364529650033458984145638811019877998786775353661) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7218981afca83d75 : q11EdgeS003G031082P06AtanSeries.hi = N3.frac (12913825885885791381943977295201245406637605563337663876108634573814017558668191271948503229472697790257903066145408980228330094425323342990088339191491) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanSeries_exact : atser q11EdgeS003G031082P06AtanRatio = q11EdgeS003G031082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082P06AtanRatio q11EdgeS003G031082P06AtanDown q11EdgeS003G031082P06AtanUp q11EdgeS003G031082P06AtanH0 q11EdgeS003G031082P06AtanP6 q11EdgeS003G031082P06AtanSeries
    q11EdgeS003G031082P06AtanDown_exact q11EdgeS003G031082P06AtanUp_exact q11EdgeS003G031082P06AtanH0_exact q11EdgeS003G031082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P06AtanDown = N3.frac (20065189807) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G031082P06AtanUp = N3.frac (80260759229) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P06AtanH0 = N3.frac (8517889147765933026331367252075053702460483538946859615494110479827754085290278835248424259991682102161180638264188773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2c46f6dc4c267299
  have hBridge7 : q11EdgeS003G031082P06AtanP6 = N3.frac (4259114029919426153948352383866684217303132813614433629959248124218049083797653492029975857627409532861417878210257524504001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0154922cc4e76e4d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (20065189807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20065189807 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G031082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20065189807 : Int) * (8517889147765933026331367252075053702460483538946859615494110479827754085290278835248424259991682102161180638264188773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (170913062504908916181788812790709967149587705125967815071472364868371730387869111521214514774396617621068854413984354741123436811 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanH0) = N3.frac (170913062504908916181788812790709967149587705125967815071472364868371730387869111521214514774396617621068854413984354741123436811) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20065189807 : Int) * (4259114029919426153948352383866684217303132813614433629959248124218049083797653492029975857627409532861417878210257524504001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (85459931419989962695493693057205943403918593560903564499936315287443868321642365698797827316921580962585553553432026683522733595917807 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanP6) = N3.frac (85459931419989962695493693057205943403918593560903564499936315287443868321642365698797827316921580962585553553432026683522733595917807) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85459931419989962695493693057205943403918593560903564499936315287443868321642365698797827316921580962585553553432026683522733595917807 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6573840878460766361191822542861995646455276427761812653841255022111066793972489669138294408993967766352734888725540514117133353532139 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanP6) / (13 : Rat)) = N3.frac (6573840878460766361191822542861995646455276427761812653841255022111066793972489669138294408993967766352734888725540514117133353532139) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((170913062504908916181788812790709967149587705125967815071472364868371730387869111521214514774396617621068854413984354741123436811 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (6573840878460766361191822542861995646455276427761812653841255022111066793972489669138294408993967766352734888725540514117133353532139 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (12913825885724562069726895778042144299670139644169570432896970531404303172200589473723593876642474534471364529650033458984145638811019877998786775353661 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanH0) - ((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanP6) / (13 : Rat))) = N3.frac (12913825885724562069726895778042144299670139644169570432896970531404303172200589473723593876642474534471364529650033458984145638811019877998786775353661) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((170913062504908916181788812790709967149587705125967815071472364868371730387869111521214514774396617621068854413984354741123436811 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (6573840878460766361191822542861995646455276427761812653841255022111066793972489669138294408993967766352734888725540514117133353532139 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (12913825885724607626444183511153027359000361677799400367962614920765994292097892703416476105995881662851618857846654283436924506806782709732926753076931 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanH0) + ((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanP6) / (13 : Rat))) = N3.frac (12913825885724607626444183511153027359000361677799400367962614920765994292097892703416476105995881662851618857846654283436924506806782709732926753076931) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((80260759229 : Int) * 274877906944 - (20065189807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G031082P06AtanUp - q11EdgeS003G031082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((12913825885724607626444183511153027359000361677799400367962614920765994292097892703416476105995881662851618857846654283436924506806782709732926753076931 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (12913825885885791381943977295201245406637605563337663876108634573814017558668191271948503229472697790257903066145408980228330094425323342990088339191491 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanH0) + ((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P06AtanUp - q11EdgeS003G031082P06AtanDown)) = N3.frac (12913825885885791381943977295201245406637605563337663876108634573814017558668191271948503229472697790257903066145408980228330094425323342990088339191491) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G031082P06AtanSeries.lo = N3.frac (12913825885724562069726895778042144299670139644169570432896970531404303172200589473723593876642474534471364529650033458984145638811019877998786775353661) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_036ad335ab042ce2
  have hBridge52 : q11EdgeS003G031082P06AtanSeries.hi = N3.frac (12913825885885791381943977295201245406637605563337663876108634573814017558668191271948503229472697790257903066145408980228330094425323342990088339191491) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7218981afca83d75
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (12913825885724562069726895778042144299670139644169570432896970531404303172200589473723593876642474534471364529650033458984145638811019877998786775353661 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (12913825885724562069726895778042144299670139644169570432896970531404303172200589473723593876642474534471364529650033458984145638811019877998786775353661 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanH0) - ((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanP6) / (13 : Rat))) = q11EdgeS003G031082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (12913825885885791381943977295201245406637605563337663876108634573814017558668191271948503229472697790257903066145408980228330094425323342990088339191491 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (12913825885885791381943977295201245406637605563337663876108634573814017558668191271948503229472697790257903066145408980228330094425323342990088339191491 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanH0) + ((q11EdgeS003G031082P06AtanDown * q11EdgeS003G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P06AtanUp - q11EdgeS003G031082P06AtanDown)) = q11EdgeS003G031082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d60499f5320e7fa6 : q11EdgeS003G031082P06AtanShifted.lo = N3.frac (5372026516961115529192185262355413015341421559253604096211899133194924942315619306237448933731431817622226876802760893674998754023288744485094149012458881012526006957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32baf32af1cf469f : q11EdgeS003G031082P06AtanShifted.hi = N3.frac (5372026516976491554637315452624917106492642988699605808430433823475630870708395742249389779265963117445271904171310224458907493530963040762165946373660086525198024019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanShifted_exact : atanS q11EdgeS003G031082P06AtanReduced = q11EdgeS003G031082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082P06AtanReduced q11EdgeS003G031082P06AtanRatio q11EdgeS003G031082P06AtanIndex q11EdgeS003G031082P06AtanSeries q11EdgeS003G031082P06AtanShifted
    q11EdgeS003G031082P06AtanIndex_exact q11EdgeS003G031082P06AtanRatio_exact q11EdgeS003G031082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082P06AtanSeries.lo = N3.frac (12913825885724562069726895778042144299670139644169570432896970531404303172200589473723593876642474534471364529650033458984145638811019877998786775353661) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_036ad335ab042ce2
  have hBridge9 : q11EdgeS003G031082P06AtanSeries.hi = N3.frac (12913825885885791381943977295201245406637605563337663876108634573814017558668191271948503229472697790257903066145408980228330094425323342990088339191491) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7218981afca83d75
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (12913825885724562069726895778042144299670139644169570432896970531404303172200589473723593876642474534471364529650033458984145638811019877998786775353661 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (5372026516961115529192185262355413015341421559253604096211899133194924942315619306237448933731431817622226876802760893674998754023288744485094149012458881012526006957 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082P06AtanSeries.lo) = N3.frac (5372026516961115529192185262355413015341421559253604096211899133194924942315619306237448933731431817622226876802760893674998754023288744485094149012458881012526006957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (12913825885885791381943977295201245406637605563337663876108634573814017558668191271948503229472697790257903066145408980228330094425323342990088339191491 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (5372026516976491554637315452624917106492642988699605808430433823475630870708395742249389779265963117445271904171310224458907493530963040762165946373660086525198024019 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082P06AtanSeries.hi) = N3.frac (5372026516976491554637315452624917106492642988699605808430433823475630870708395742249389779265963117445271904171310224458907493530963040762165946373660086525198024019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082P06AtanShifted.lo = N3.frac (5372026516961115529192185262355413015341421559253604096211899133194924942315619306237448933731431817622226876802760893674998754023288744485094149012458881012526006957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d60499f5320e7fa6
  have hBridge21 : q11EdgeS003G031082P06AtanShifted.hi = N3.frac (5372026516976491554637315452624917106492642988699605808430433823475630870708395742249389779265963117445271904171310224458907493530963040762165946373660086525198024019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_32baf32af1cf469f
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (5372026516961115529192185262355413015341421559253604096211899133194924942315619306237448933731431817622226876802760893674998754023288744485094149012458881012526006957 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (5372026516961115529192185262355413015341421559253604096211899133194924942315619306237448933731431817622226876802760893674998754023288744485094149012458881012526006957 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082P06AtanSeries.lo) = q11EdgeS003G031082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (5372026516976491554637315452624917106492642988699605808430433823475630870708395742249389779265963117445271904171310224458907493530963040762165946373660086525198024019 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (5372026516976491554637315452624917106492642988699605808430433823475630870708395742249389779265963117445271904171310224458907493530963040762165946373660086525198024019 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082P06AtanSeries.hi) = q11EdgeS003G031082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c2e4c341d2f338a : q11EdgeS003G031082P06AtanPositive.lo = N3.frac (21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a173512b4abfd7f : q11EdgeS003G031082P06AtanPositive.hi = N3.frac (21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P06AtanPositive_exact : atanP q11EdgeS003G031082P06AtanMagnitude = q11EdgeS003G031082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082P06AtanMagnitude q11EdgeS003G031082P06AtanReduced q11EdgeS003G031082P06AtanShifted q11EdgeS003G031082P06AtanPositive
    q11EdgeS003G031082P06AtanReduced_exact q11EdgeS003G031082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P06AtanMagnitude = N3.frac (1702922302609286132721) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (1702922302609286132721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1142659621784286132720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082P06AtanShifted.lo = N3.frac (5372026516961115529192185262355413015341421559253604096211899133194924942315619306237448933731431817622226876802760893674998754023288744485094149012458881012526006957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d60499f5320e7fa6
  have hBridge24 : q11EdgeS003G031082P06AtanShifted.hi = N3.frac (5372026516976491554637315452624917106492642988699605808430433823475630870708395742249389779265963117445271904171310224458907493530963040762165946373660086525198024019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_32baf32af1cf469f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (5372026516976491554637315452624917106492642988699605808430433823475630870708395742249389779265963117445271904171310224458907493530963040762165946373660086525198024019 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P06AtanShifted.hi) = N3.frac (21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (5372026516961115529192185262355413015341421559253604096211899133194924942315619306237448933731431817622226876802760893674998754023288744485094149012458881012526006957 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P06AtanShifted.lo) = N3.frac (21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082P06AtanPositive.lo = N3.frac (21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c2e4c341d2f338a
  have hBridge46 : q11EdgeS003G031082P06AtanPositive.hi = N3.frac (21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a173512b4abfd7f
  have hInt47 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P06AtanShifted.hi) = q11EdgeS003G031082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P06AtanShifted.lo) = q11EdgeS003G031082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082P06AtanValue_exact : atanI q11EdgeS003G031082P06AtanArgument = q11EdgeS003G031082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082P06AtanArgument q11EdgeS003G031082P06AtanMagnitude q11EdgeS003G031082P06AtanPositive q11EdgeS003G031082P06AtanValue
    q11EdgeS003G031082P06AtanMagnitude_exact q11EdgeS003G031082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P06AtanArgument = N3.frac (1702922302609286132721) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (1702922302609286132721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1702922302609286132721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P06AtanPositive.lo = N3.frac (21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c2e4c341d2f338a
  have hBridge10 : q11EdgeS003G031082P06AtanPositive.hi = N3.frac (21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a173512b4abfd7f
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1377633281351 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3448910268463351969273838817669699812618628306175758171595514461861956680196592241784657532110124002295514059184326787442655716785211578107278973670588115629046235136 rfl
  have hInt13 : (21176539038628682622299761028709831593687585884163455984016333459322816594024431908114933465035080163154712881511401347466316773369195914058906884205500347188417970861 : Int) * 1099511627776 < ((1377633281351 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13452431492231824720940589934257364639598391325596312199852890014859782499507295060897937229007062997811986435090163756827230589040935154058807682329411884370953764863 rfl
  have hBridge14 : (rdn q11EdgeS003G031082P06AtanPositive.lo) = N3.frac (1377633281351) 1099511627776 := root129_rdn_cert (1377633281351 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1377633281353 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3453687366584574709024647359761580258755002834119878484915377786279412945029514514206033605887264687420798876772721304320444087014087877264340947290887378286074134527 rfl
  have hInt17 : (21176539038644058647829397927782811568289879457369093018495953247762382874274450366510483006468130899491170882685536613250763015348242663057328113095832286361920421203 : Int) * 1099511627776 ≤ (1377633281353 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13447654394110601981189781392165484193462016797652191886533026690442326234674372788476561155229922312686701617501769239949442218812058854901745708709112621713925865472 rfl
  have hBridge18 : (rup q11EdgeS003G031082P06AtanPositive.hi) = N3.frac (1377633281353) 1099511627776 := root129_rup_cert (1377633281353 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082P06AtanValue.lo = N3.frac (1377633281351) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082P06AtanValue.hi = N3.frac (1377633281353) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1377633281351 : Int) * 1099511627776 = (1377633281351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082P06AtanPositive.lo) = q11EdgeS003G031082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1377633281353 : Int) * 1099511627776 = (1377633281353 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082P06AtanPositive.hi) = q11EdgeS003G031082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082P06 : EV := ⟨⟨((-190992507921 : Rat) / 549755813888), ((-190992507919 : Rat) / 549755813888)⟩, ⟨((177569349845 : Rat) / 549755813888), ((355138699691 : Rat) / 1099511627776)⟩, ⟨((1377633281351 : Rat) / 1099511627776), ((1377633281353 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G031082P06AtU_exact : edge q11EdgeS003G031082P06U q11EdgeS003G031082Y = q11EdgeS003G031082P06 := by
  refine q11Edge082_exact q11EdgeS003G031082P06U q11EdgeS003G031082Y q11EdgeS003G031082P06LogArgument q11EdgeS003G031082P06AtanArgument q11EdgeS003G031082P06LogValue q11EdgeS003G031082P06AtanValue q11EdgeS003G031082P06
    q11EdgeS003G031082P06LogArgument_exact q11EdgeS003G031082P06AtanArgument_exact q11EdgeS003G031082P06LogValue_exact q11EdgeS003G031082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P06U = N3.frac (1702922302609286132721) (1297885322022877645000) := rfl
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
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (1702922302609286132721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1702922302609286132721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082P06LogValue.lo = N3.frac (177569349845) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G031082P06LogValue.hi = N3.frac (355138699691) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (177569349845 : Int) * (549755813888 : Int) = (177569349845 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.lo) = N3.frac (177569349845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (355138699691 : Int) * (1099511627776 : Int) = (355138699691 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.hi) = N3.frac (355138699691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082P06AtanValue.lo = N3.frac (1377633281351) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082P06AtanValue.hi = N3.frac (1377633281353) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((177569349845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-372186464043 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.lo) - (1 : Rat)) = N3.frac (-372186464043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1702922302609286132721 : Int) * (-372186464043 : Int) * (713520001541976070282815733760000 : Int) = (-633804630348113838313862992251003 : Int) * 1297885322022877645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.lo) - (1 : Rat))) = N3.frac (-633804630348113838313862992251003) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (1377633281351 : Int) * (4459500009637350439267598336 : Int) = (2411989110635789805608046875 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082P06AtanValue.lo) = N3.frac (2411989110635789805608046875) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-633804630348113838313862992251003 : Int) * 4459500009637350439267598336 + (2411989110635789805608046875 : Int) * 713520001541976070282815733760000) * (713520001541976070282815733760000 : Int) = (-247886372646387469416575492251003 : Int) * 713520001541976070282815733760000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P06AtanValue.lo)) = N3.frac (-247886372646387469416575492251003) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((355138699691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-744372928085 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.hi) - (1 : Rat)) = N3.frac (-744372928085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (285408000616790428113126293504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1702922302609286132721 : Int) * (-744372928085 : Int) * (285408000616790428113126293504000 : Int) = (-253521852138904950865023339673857 : Int) * 1297885322022877645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.hi) - (1 : Rat))) = N3.frac (-253521852138904950865023339673857) (285408000616790428113126293504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (1377633281353 : Int) * (4459500009637350439267598336 : Int) = (2411989110639291447363203125 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082P06AtanValue.hi) = N3.frac (2411989110639291447363203125) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (285408000616790428113126293504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (285408000616790428113126293504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-253521852138904950865023339673857 : Int) * 4459500009637350439267598336 + (2411989110639291447363203125 : Int) * 285408000616790428113126293504000) * (285408000616790428113126293504000 : Int) = (-99154549057990298233778339673857 : Int) * 285408000616790428113126293504000 * 4459500009637350439267598336 := rfl
  have hBridge77 : ((q11EdgeS003G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P06AtanValue.hi)) = N3.frac (-99154549057990298233778339673857) (285408000616790428113126293504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (713520001541976070282815733760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-381985015842 : Int) * 713520001541976070282815733760000 ≤ (-247886372646387469416575492251003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677986290737936960191671327260672 rfl
  have hInt80 : (-247886372646387469416575492251003 : Int) * 1099511627776 < ((-381985015842 : Int)+1) * 713520001541976070282815733760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35533710804039110091144406499327 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P06AtanValue.lo))) = N3.frac (-381985015842) 1099511627776 := root129_rdn_cert (-381985015842 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (285408000616790428113126293504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-381985015838 : Int)-1) * 285408000616790428113126293504000 < (-99154549057990298233778339673857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35853221898818066359651787603967 rfl
  have hInt84 : (-99154549057990298233778339673857 : Int) * 1099511627776 ≤ (-381985015838 : Int) * 285408000616790428113126293504000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249554778717972361753474505900032 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P06AtanValue.hi))) = N3.frac (-381985015838) 1099511627776 := root129_rup_cert (-381985015838 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082P06.g.lo = N3.frac (-190992507921) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-381985015842 : Int) * 549755813888 = (-190992507921 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P06AtanValue.lo))) = q11EdgeS003G031082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082P06.g.hi = N3.frac (-190992507919) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-381985015838 : Int) * 549755813888 = (-190992507919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P06AtanValue.hi))) = q11EdgeS003G031082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082P06.l.lo = N3.frac (177569349845) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (177569349845 : Int) * 549755813888 = (177569349845 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.lo) = q11EdgeS003G031082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082P06.l.hi = N3.frac (355138699691) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (355138699691 : Int) * 1099511627776 = (355138699691 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P06LogValue.hi) = q11EdgeS003G031082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082P06.a.lo = N3.frac (1377633281351) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1377633281351 : Int) * 1099511627776 = (1377633281351 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082P06AtanValue.lo = q11EdgeS003G031082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082P06.a.hi = N3.frac (1377633281353) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1377633281353 : Int) * 1099511627776 = (1377633281353 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G031082P06AtanValue.hi = q11EdgeS003G031082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082P06_exact : edge (q11EdgeS003G031082X - pinnedEdge 6) q11EdgeS003G031082Y = q11EdgeS003G031082P06 := by
  rw [q11EdgeS003G031082P06U_exact]
  exact q11EdgeS003G031082P06AtU_exact

end Li2Lean.P0.Q11Data
end
