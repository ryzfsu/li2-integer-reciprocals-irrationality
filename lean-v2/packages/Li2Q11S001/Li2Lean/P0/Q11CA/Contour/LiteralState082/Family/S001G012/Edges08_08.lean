/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G012.Coordinates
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
def q11EdgeS001G012082P08U : Rat := ((5770636080205851451471 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082P08LogArgument : Rat := ((33513044411769377491722718167432717468063841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082P08AtanArgument : Rat := ((824376582886550207353 : Rat) / 65900921550000000000)
theorem q11EdgeS001G012082P08U_exact : q11EdgeS001G012082X - pinnedEdge 8 = q11EdgeS001G012082P08U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 32 - (40 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (5770636080205851451471 : Int) * 5008115926149227645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G012082X - pinnedEdge 8) = N3.frac (5770636080205851451471) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082P08U = N3.frac (5770636080205851451471) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5770636080205851451471 : Int) * 5008115926149227645000 = (5770636080205851451471 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X - pinnedEdge 8) = q11EdgeS001G012082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082P08LogArgument_exact : q11EdgeS001G012082P08U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082P08LogArgument := by
  have hBridge1 : q11EdgeS001G012082P08U = N3.frac (5770636080205851451471) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5770636080205851451471 : Int) * (5770636080205851451471 : Int) * (25081225129749536167070217430032246025000000 : Int) = (33300240770173554026000218167432717468063841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082P08U * q11EdgeS001G012082P08U) = N3.frac (33300240770173554026000218167432717468063841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08U ^ 2) = (q11EdgeS001G012082P08U * q11EdgeS001G012082P08U) := pow_two q11EdgeS001G012082P08U
  have hBridge8 : (q11EdgeS001G012082P08U ^ 2) = N3.frac (33300240770173554026000218167432717468063841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt10 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92261290170000000 : Int) * (92261290170000000 : Int) * (1003249005189981446682808697201289841 : Int) = (8512145663832938628900000000000000 : Int) * 1001623185229845529 * 1001623185229845529 := rfl
  have hBridge14 : (q11EdgeS001G012082Y * q11EdgeS001G012082Y) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G012082Y ^ 2) = (q11EdgeS001G012082Y * q11EdgeS001G012082Y) := pow_two q11EdgeS001G012082Y
  have hBridge16 : (q11EdgeS001G012082Y ^ 2) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := hBridge15.trans hBridge14
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33300240770173554026000218167432717468063841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (33513044411769377491722718167432717468063841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082P08U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (33513044411769377491722718167432717468063841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082P08LogArgument = N3.frac (33513044411769377491722718167432717468063841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33513044411769377491722718167432717468063841 : Int) * 25081225129749536167070217430032246025000000 = (33513044411769377491722718167432717468063841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082P08U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082P08AtanArgument_exact : q11EdgeS001G012082P08U / q11EdgeS001G012082Y = q11EdgeS001G012082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G012082P08U = N3.frac (5770636080205851451471) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65900921550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5770636080205851451471 : Int) * 1001623185229845529 * (65900921550000000000 : Int) = (824376582886550207353 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082P08U / q11EdgeS001G012082Y) = N3.frac (824376582886550207353) (65900921550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082P08AtanArgument = N3.frac (824376582886550207353) (65900921550000000000) := rfl
  have hInt10 : (65900921550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65900921550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (824376582886550207353 : Int) * 65900921550000000000 = (824376582886550207353 : Int) * 65900921550000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082P08U / q11EdgeS001G012082Y) = q11EdgeS001G012082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082P08LogK : Int := 1
def q11EdgeS001G012082P08LogDown : Rat := ((183643252185 : Rat) / 274877906944)
def q11EdgeS001G012082P08LogUp : Rat := ((734573008741 : Rat) / 1099511627776)
def q11EdgeS001G012082P08LogY : Rat := ((-91234654759 : Rat) / 458521159129)
theorem q11EdgeS001G012082P08LogK_exact : logRed q11EdgeS001G012082P08LogArgument = q11EdgeS001G012082P08LogK := by
  have hBridge1 : q11EdgeS001G012082P08LogArgument = N3.frac (33513044411769377491722718167432717468063841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3194765523044047552316320806776061729337761 : Int) * 33513044411769377491722718167432717468063841 + (-4268783454759172128238090318902809823277592 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082P08LogArgument.num = (33513044411769377491722718167432717468063841 : Int) ∧ q11EdgeS001G012082P08LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (3194765523044047552316320806776061729337761) (-4268783454759172128238090318902809823277592) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33513044411769377491722718167432717468063841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33513044411769377491722718167432717468063841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33513044411769377491722718167432717468063841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25081225129749536167070217430032246025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25081225129749536167070217430032246025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25081225129749536167070217430032246025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33513044411769377491722718167432717468063841 : Int) * 1 * (25081225129749536167070217430032246025000000 : Int) = (33513044411769377491722718167432717468063841 : Int) * 25081225129749536167070217430032246025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082P08LogArgument / pow2z (0 : Int)) = N3.frac (33513044411769377491722718167432717468063841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt41 : (4 : Int) * 25081225129749536167070217430032246025000000 < (33513044411769377491722718167432717468063841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214232716309987806887284782169168304191522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G012082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G012082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33513044411769377491722718167432717468063841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G012082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G012082P08LogDown_exact : rdn (q11EdgeS001G012082P08LogArgument / pow2z q11EdgeS001G012082P08LogK) = q11EdgeS001G012082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P08LogArgument = N3.frac (33513044411769377491722718167432717468063841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50162450259499072334140434860064492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33513044411769377491722718167432717468063841 : Int) * 1 * (50162450259499072334140434860064492050000000 : Int) = (33513044411769377491722718167432717468063841 : Int) * 25081225129749536167070217430032246025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P08LogArgument / pow2z q11EdgeS001G012082P08LogK) = N3.frac (33513044411769377491722718167432717468063841) (50162450259499072334140434860064492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50162450259499072334140434860064492050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734573008740 : Int) * 50162450259499072334140434860064492050000000 ≤ (33513044411769377491722718167432717468063841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23101328505827961863680098661672595996847616 rfl
  have hInt18 : (33513044411769377491722718167432717468063841 : Int) * 1099511627776 < ((734573008740 : Int)+1) * 50162450259499072334140434860064492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27061121753671110470460336198391896053152383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082P08LogArgument / pow2z q11EdgeS001G012082P08LogK)) = N3.frac (734573008740) 1099511627776 := root129_rdn_cert (734573008740 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P08LogDown = N3.frac (183643252185) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734573008740 : Int) * 274877906944 = (183643252185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082P08LogArgument / pow2z q11EdgeS001G012082P08LogK)) = q11EdgeS001G012082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P08LogUp_exact : rup (q11EdgeS001G012082P08LogArgument / pow2z q11EdgeS001G012082P08LogK) = q11EdgeS001G012082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P08LogArgument = N3.frac (33513044411769377491722718167432717468063841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50162450259499072334140434860064492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33513044411769377491722718167432717468063841 : Int) * 1 * (50162450259499072334140434860064492050000000 : Int) = (33513044411769377491722718167432717468063841 : Int) * 25081225129749536167070217430032246025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P08LogArgument / pow2z q11EdgeS001G012082P08LogK) = N3.frac (33513044411769377491722718167432717468063841) (50162450259499072334140434860064492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50162450259499072334140434860064492050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734573008741 : Int)-1) * 50162450259499072334140434860064492050000000 < (33513044411769377491722718167432717468063841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23101328505827961863680098661672595996847615 rfl
  have hInt18 : (33513044411769377491722718167432717468063841 : Int) * 1099511627776 ≤ (734573008741 : Int) * 50162450259499072334140434860064492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27061121753671110470460336198391896053152384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082P08LogArgument / pow2z q11EdgeS001G012082P08LogK)) = N3.frac (734573008741) 1099511627776 := root129_rup_cert (734573008741 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P08LogUp = N3.frac (734573008741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734573008741 : Int) * 1099511627776 = (734573008741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082P08LogArgument / pow2z q11EdgeS001G012082P08LogK)) = q11EdgeS001G012082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P08LogY_exact : logCoordinate q11EdgeS001G012082P08LogDown = q11EdgeS001G012082P08LogY := by
  have hBridge1 : q11EdgeS001G012082P08LogDown = N3.frac (183643252185) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183643252185 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91234654759 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082P08LogDown - (1 : Rat)) = N3.frac (-91234654759) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183643252185 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458521159129 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082P08LogDown + (1 : Rat)) = N3.frac (458521159129) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91234654759 : Int) * 274877906944 * (458521159129 : Int) = (-91234654759 : Int) * 274877906944 * (458521159129 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082P08LogDown - (1 : Rat)) / (q11EdgeS001G012082P08LogDown + (1 : Rat))) = N3.frac (-91234654759) (458521159129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082P08LogDown = ((q11EdgeS001G012082P08LogDown - (1 : Rat)) / (q11EdgeS001G012082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082P08LogDown = N3.frac (-91234654759) (458521159129) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt23 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91234654759 : Int) * 458521159129 = (-91234654759 : Int) * 458521159129 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082P08LogDown = q11EdgeS001G012082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082P08LogH0 : Rat := ((1442544712113148878415117453878611003256149809916741806672532664354180290419875326472013591206022868223434695991429650348 : Rat) / 1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465)
def q11EdgeS001G012082P08LogH1 : Rat := ((2311782361174470729992368012056313151079579797297016994726091673727447904896412893834459196849443 : Rat) / 6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865)
def q11EdgeS001G012082P08LogH2 : Rat := ((6627966024157989544685116445301612328100884067457563609564649181844407648 : Rat) / 32200271141801916157543978052263694929746487481594336847180906059577218265)
def q11EdgeS001G012082P08LogH3 : Rat := ((4515068802495548574721892571747481541076811902479 : Rat) / 30631676098252716130202295368032719183215976928533)
def q11EdgeS001G012082P08LogH4 : Rat := ((2387572047119964432557780 : Rat) / 20813923683531172263825459)
def q11EdgeS001G012082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P08LogP1 : Rat := ((8323762228993921348081 : Rat) / 210241653369001740038641)
def q11EdgeS001G012082P08LogP2 : Rat := ((69285017644825853934506815815107152362382561 : Rat) / 44201552811331480707362619578690792472173126881)
def q11EdgeS001G012082P08LogP3 : Rat := ((576712012907178820757254203687408958865475001059190246862165215441 : Rat) / 9293007544531577534644726710610012966737803024991150605247014735808721)
def q11EdgeS001G012082P08LogP4 : Rat := ((4800413670043829919584025143097054974382240220616277358478441615618768593673664516918721 : Rat) / 1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161)
def q11EdgeS001G012082P08LogP5 : Rat := ((39957501990256920215366210118342797226781622593947119478734177113141491253465386569861229970713578808626324401 : Rat) / 410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201)
def q11EdgeS001G012082P08LogP6 : Rat := ((332596745831449990748380283638569229924067195717367633152063081770159474642929366683168376714235499671533440014520435688425944824481 : Rat) / 86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841)
theorem q11EdgeS001G012082P08LogH6_exact : hsum (q11EdgeS001G012082P08LogY ^ 2) 6 0 = q11EdgeS001G012082P08LogH6 := by
  have hBridge1 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt2 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge6 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge8 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082P08LogH5_exact : hsum (q11EdgeS001G012082P08LogY ^ 2) 5 1 = q11EdgeS001G012082P08LogH5 := by
  have hBridge1 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt2 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge6 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge8 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8323762228993921348081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210241653369001740038641 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH6)) = q11EdgeS001G012082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 5 0 q11EdgeS001G012082P08LogH6 q11EdgeS001G012082P08LogH5 q11EdgeS001G012082P08LogH6_exact hBridge32
theorem q11EdgeS001G012082P08LogH4_exact : hsum (q11EdgeS001G012082P08LogY ^ 2) 4 2 = q11EdgeS001G012082P08LogH4 := by
  have hBridge1 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt2 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge6 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge8 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P08LogH4 = N3.frac (2387572047119964432557780) (20813923683531172263825459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2312658187059019140425051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8323762228993921348081 : Int) * (1 : Int) * (2312658187059019140425051 : Int) = (8323762228993921348081 : Int) * 210241653369001740038641 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH5) = N3.frac (8323762228993921348081) (2312658187059019140425051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2312658187059019140425051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20813923683531172263825459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2312658187059019140425051 + (8323762228993921348081 : Int) * 9) * (20813923683531172263825459 : Int) = (2387572047119964432557780 : Int) * 9 * 2312658187059019140425051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH5)) = N3.frac (2387572047119964432557780) (20813923683531172263825459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20813923683531172263825459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20813923683531172263825459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2387572047119964432557780 : Int) * 20813923683531172263825459 = (2387572047119964432557780 : Int) * 20813923683531172263825459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH5)) = q11EdgeS001G012082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 4 1 q11EdgeS001G012082P08LogH5 q11EdgeS001G012082P08LogH4 q11EdgeS001G012082P08LogH5_exact hBridge32
theorem q11EdgeS001G012082P08LogH3_exact : hsum (q11EdgeS001G012082P08LogY ^ 2) 3 3 = q11EdgeS001G012082P08LogH3 := by
  have hBridge1 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt2 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge6 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge8 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P08LogH3 = N3.frac (4515068802495548574721892571747481541076811902479) (30631676098252716130202295368032719183215976928533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P08LogH4 = N3.frac (2387572047119964432557780) (20813923683531172263825459) := rfl
  have hInt19 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20813923683531172263825459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4375953728321816590028899338290388454745139561219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8323762228993921348081 : Int) * (2387572047119964432557780 : Int) * (4375953728321816590028899338290388454745139561219 : Int) = (19873582024818854956141890493870440904524620180 : Int) * 210241653369001740038641 * 20813923683531172263825459 := rfl
  have hBridge23 : ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH4) = N3.frac (19873582024818854956141890493870440904524620180) (4375953728321816590028899338290388454745139561219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4375953728321816590028899338290388454745139561219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30631676098252716130202295368032719183215976928533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4375953728321816590028899338290388454745139561219 + (19873582024818854956141890493870440904524620180 : Int) * 7) * (30631676098252716130202295368032719183215976928533 : Int) = (4515068802495548574721892571747481541076811902479 : Int) * 7 * 4375953728321816590028899338290388454745139561219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH4)) = N3.frac (4515068802495548574721892571747481541076811902479) (30631676098252716130202295368032719183215976928533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30631676098252716130202295368032719183215976928533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30631676098252716130202295368032719183215976928533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4515068802495548574721892571747481541076811902479 : Int) * 30631676098252716130202295368032719183215976928533 = (4515068802495548574721892571747481541076811902479 : Int) * 30631676098252716130202295368032719183215976928533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH4)) = q11EdgeS001G012082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 3 2 q11EdgeS001G012082P08LogH4 q11EdgeS001G012082P08LogH3 q11EdgeS001G012082P08LogH4_exact hBridge32
theorem q11EdgeS001G012082P08LogH2_exact : hsum (q11EdgeS001G012082P08LogY ^ 2) 2 4 = q11EdgeS001G012082P08LogH2 := by
  have hBridge1 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt2 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge6 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge8 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P08LogH2 = N3.frac (6627966024157989544685116445301612328100884067457563609564649181844407648) (32200271141801916157543978052263694929746487481594336847180906059577218265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P08LogH3 = N3.frac (4515068802495548574721892571747481541076811902479) (30631676098252716130202295368032719183215976928533) := rfl
  have hInt19 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30631676098252716130202295368032719183215976928533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6440054228360383231508795610452738985949297496318867369436181211915443653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8323762228993921348081 : Int) * (4515068802495548574721892571747481541076811902479 : Int) * (6440054228360383231508795610452738985949297496318867369436181211915443653 : Int) = (37582359159521262635264166969774668430317314227739248025693593985792799 : Int) * 210241653369001740038641 * 30631676098252716130202295368032719183215976928533 := rfl
  have hBridge23 : ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH3) = N3.frac (37582359159521262635264166969774668430317314227739248025693593985792799) (6440054228360383231508795610452738985949297496318867369436181211915443653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6440054228360383231508795610452738985949297496318867369436181211915443653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32200271141801916157543978052263694929746487481594336847180906059577218265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6440054228360383231508795610452738985949297496318867369436181211915443653 + (37582359159521262635264166969774668430317314227739248025693593985792799 : Int) * 5) * (32200271141801916157543978052263694929746487481594336847180906059577218265 : Int) = (6627966024157989544685116445301612328100884067457563609564649181844407648 : Int) * 5 * 6440054228360383231508795610452738985949297496318867369436181211915443653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH3)) = N3.frac (6627966024157989544685116445301612328100884067457563609564649181844407648) (32200271141801916157543978052263694929746487481594336847180906059577218265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32200271141801916157543978052263694929746487481594336847180906059577218265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32200271141801916157543978052263694929746487481594336847180906059577218265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6627966024157989544685116445301612328100884067457563609564649181844407648 : Int) * 32200271141801916157543978052263694929746487481594336847180906059577218265 = (6627966024157989544685116445301612328100884067457563609564649181844407648 : Int) * 32200271141801916157543978052263694929746487481594336847180906059577218265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH3)) = q11EdgeS001G012082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 2 3 q11EdgeS001G012082P08LogH3 q11EdgeS001G012082P08LogH2 q11EdgeS001G012082P08LogH3_exact hBridge32
theorem q11EdgeS001G012082P08LogH1_exact : hsum (q11EdgeS001G012082P08LogY ^ 2) 1 5 = q11EdgeS001G012082P08LogH1 := by
  have hBridge1 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt2 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge6 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge8 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P08LogH1 = N3.frac (2311782361174470729992368012056313151079579797297016994726091673727447904896412893834459196849443) (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P08LogH2 = N3.frac (6627966024157989544685116445301612328100884067457563609564649181844407648) (32200271141801916157543978052263694929746487481594336847180906059577218265) := rfl
  have hInt19 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32200271141801916157543978052263694929746487481594336847180906059577218265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8323762228993921348081 : Int) * (6627966024157989544685116445301612328100884067457563609564649181844407648 : Int) * (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 : Int) = (55169613246941285802235065202363323090115922997899151537096882548985888213797347103491066523488 : Int) * 210241653369001740038641 * 32200271141801916157543978052263694929746487481594336847180906059577218265 := rfl
  have hBridge23 : ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH2) = N3.frac (55169613246941285802235065202363323090115922997899151537096882548985888213797347103491066523488) (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 + (55169613246941285802235065202363323090115922997899151537096882548985888213797347103491066523488 : Int) * 3) * (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 : Int) = (2311782361174470729992368012056313151079579797297016994726091673727447904896412893834459196849443 : Int) * 3 * 6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH2)) = N3.frac (2311782361174470729992368012056313151079579797297016994726091673727447904896412893834459196849443) (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2311782361174470729992368012056313151079579797297016994726091673727447904896412893834459196849443 : Int) * 6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 = (2311782361174470729992368012056313151079579797297016994726091673727447904896412893834459196849443 : Int) * 6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH2)) = q11EdgeS001G012082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 1 4 q11EdgeS001G012082P08LogH2 q11EdgeS001G012082P08LogH1 q11EdgeS001G012082P08LogH2_exact hBridge32
theorem q11EdgeS001G012082P08LogH0_exact : hsum (q11EdgeS001G012082P08LogY ^ 2) 0 6 = q11EdgeS001G012082P08LogH0 := by
  have hBridge1 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt2 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge6 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge8 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P08LogH0 = N3.frac (1442544712113148878415117453878611003256149809916741806672532664354180290419875326472013591206022868223434695991429650348) (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P08LogH1 = N3.frac (2311782361174470729992368012056313151079579797297016994726091673727447904896412893834459196849443) (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865) := rfl
  have hInt19 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8323762228993921348081 : Int) * (2311782361174470729992368012056313151079579797297016994726091673727447904896412893834459196849443 : Int) * (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 : Int) = (19242726699598443021090466769425478589280336566860511530415580931195955141310072530197787331643746264423190934553968883 : Int) * 210241653369001740038641 * 6769838243782588332570398840561849483968391622897353529566984373535386050047846640192904390977865 := rfl
  have hBridge23 : ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH1) = N3.frac (19242726699598443021090466769425478589280336566860511530415580931195955141310072530197787331643746264423190934553968883) (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 + (19242726699598443021090466769425478589280336566860511530415580931195955141310072530197787331643746264423190934553968883 : Int) * 1) * (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 : Int) = (1442544712113148878415117453878611003256149809916741806672532664354180290419875326472013591206022868223434695991429650348 : Int) * 1 * 1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH1)) = N3.frac (1442544712113148878415117453878611003256149809916741806672532664354180290419875326472013591206022868223434695991429650348) (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1442544712113148878415117453878611003256149809916741806672532664354180290419875326472013591206022868223434695991429650348 : Int) * 1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 = (1442544712113148878415117453878611003256149809916741806672532664354180290419875326472013591206022868223434695991429650348 : Int) * 1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P08LogY ^ 2) * q11EdgeS001G012082P08LogH1)) = q11EdgeS001G012082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 0 5 q11EdgeS001G012082P08LogH1 q11EdgeS001G012082P08LogH0 q11EdgeS001G012082P08LogH1_exact hBridge32
theorem q11EdgeS001G012082P08LogP0_exact : (q11EdgeS001G012082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P08LogP0 := by
  have hBridge1 : q11EdgeS001G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082P08LogP1_exact : (q11EdgeS001G012082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P08LogP1 := by
  have hBridge1 : q11EdgeS001G012082P08LogP1 = N3.frac (8323762228993921348081) (210241653369001740038641) := rfl
  have hBridge2 : q11EdgeS001G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt4 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge8 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge10 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8323762228993921348081 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 1 * 210241653369001740038641 := rfl
  have hBridge15 : (q11EdgeS001G012082P08LogP0 * (q11EdgeS001G012082P08LogY ^ 2)) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8323762228993921348081 : Int) * 210241653369001740038641 = (8323762228993921348081 : Int) * 210241653369001740038641 := rfl
  have hBridge19 : (q11EdgeS001G012082P08LogP0 * (q11EdgeS001G012082P08LogY ^ 2)) = q11EdgeS001G012082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 0 q11EdgeS001G012082P08LogP0 q11EdgeS001G012082P08LogP1 q11EdgeS001G012082P08LogP0_exact hBridge19
theorem q11EdgeS001G012082P08LogP2_exact : (q11EdgeS001G012082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P08LogP2 := by
  have hBridge1 : q11EdgeS001G012082P08LogP2 = N3.frac (69285017644825853934506815815107152362382561) (44201552811331480707362619578690792472173126881) := rfl
  have hBridge2 : q11EdgeS001G012082P08LogP1 = N3.frac (8323762228993921348081) (210241653369001740038641) := rfl
  have hBridge3 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt4 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge8 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge10 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge9.trans hBridge8
  have hInt11 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44201552811331480707362619578690792472173126881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8323762228993921348081 : Int) * (8323762228993921348081 : Int) * (44201552811331480707362619578690792472173126881 : Int) = (69285017644825853934506815815107152362382561 : Int) * 210241653369001740038641 * 210241653369001740038641 := rfl
  have hBridge15 : (q11EdgeS001G012082P08LogP1 * (q11EdgeS001G012082P08LogY ^ 2)) = N3.frac (69285017644825853934506815815107152362382561) (44201552811331480707362619578690792472173126881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44201552811331480707362619578690792472173126881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44201552811331480707362619578690792472173126881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69285017644825853934506815815107152362382561 : Int) * 44201552811331480707362619578690792472173126881 = (69285017644825853934506815815107152362382561 : Int) * 44201552811331480707362619578690792472173126881 := rfl
  have hBridge19 : (q11EdgeS001G012082P08LogP1 * (q11EdgeS001G012082P08LogY ^ 2)) = q11EdgeS001G012082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 1 q11EdgeS001G012082P08LogP1 q11EdgeS001G012082P08LogP2 q11EdgeS001G012082P08LogP1_exact hBridge19
theorem q11EdgeS001G012082P08LogP3_exact : (q11EdgeS001G012082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P08LogP3 := by
  have hBridge1 : q11EdgeS001G012082P08LogP3 = N3.frac (576712012907178820757254203687408958865475001059190246862165215441) (9293007544531577534644726710610012966737803024991150605247014735808721) := rfl
  have hBridge2 : q11EdgeS001G012082P08LogP2 = N3.frac (69285017644825853934506815815107152362382561) (44201552811331480707362619578690792472173126881) := rfl
  have hBridge3 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt4 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge8 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge10 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge9.trans hBridge8
  have hInt11 : (44201552811331480707362619578690792472173126881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9293007544531577534644726710610012966737803024991150605247014735808721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69285017644825853934506815815107152362382561 : Int) * (8323762228993921348081 : Int) * (9293007544531577534644726710610012966737803024991150605247014735808721 : Int) = (576712012907178820757254203687408958865475001059190246862165215441 : Int) * 44201552811331480707362619578690792472173126881 * 210241653369001740038641 := rfl
  have hBridge15 : (q11EdgeS001G012082P08LogP2 * (q11EdgeS001G012082P08LogY ^ 2)) = N3.frac (576712012907178820757254203687408958865475001059190246862165215441) (9293007544531577534644726710610012966737803024991150605247014735808721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9293007544531577534644726710610012966737803024991150605247014735808721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9293007544531577534644726710610012966737803024991150605247014735808721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (576712012907178820757254203687408958865475001059190246862165215441 : Int) * 9293007544531577534644726710610012966737803024991150605247014735808721 = (576712012907178820757254203687408958865475001059190246862165215441 : Int) * 9293007544531577534644726710610012966737803024991150605247014735808721 := rfl
  have hBridge19 : (q11EdgeS001G012082P08LogP2 * (q11EdgeS001G012082P08LogY ^ 2)) = q11EdgeS001G012082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 2 q11EdgeS001G012082P08LogP2 q11EdgeS001G012082P08LogP3 q11EdgeS001G012082P08LogP2_exact hBridge19
theorem q11EdgeS001G012082P08LogP4_exact : (q11EdgeS001G012082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P08LogP4 := by
  have hBridge1 : q11EdgeS001G012082P08LogP4 = N3.frac (4800413670043829919584025143097054974382240220616277358478441615618768593673664516918721) (1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161) := rfl
  have hBridge2 : q11EdgeS001G012082P08LogP3 = N3.frac (576712012907178820757254203687408958865475001059190246862165215441) (9293007544531577534644726710610012966737803024991150605247014735808721) := rfl
  have hBridge3 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt4 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge8 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge10 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge9.trans hBridge8
  have hInt11 : (9293007544531577534644726710610012966737803024991150605247014735808721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (576712012907178820757254203687408958865475001059190246862165215441 : Int) * (8323762228993921348081 : Int) * (1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161 : Int) = (4800413670043829919584025143097054974382240220616277358478441615618768593673664516918721 : Int) * 9293007544531577534644726710610012966737803024991150605247014735808721 * 210241653369001740038641 := rfl
  have hBridge15 : (q11EdgeS001G012082P08LogP3 * (q11EdgeS001G012082P08LogY ^ 2)) = N3.frac (4800413670043829919584025143097054974382240220616277358478441615618768593673664516918721) (1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4800413670043829919584025143097054974382240220616277358478441615618768593673664516918721 : Int) * 1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161 = (4800413670043829919584025143097054974382240220616277358478441615618768593673664516918721 : Int) * 1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161 := rfl
  have hBridge19 : (q11EdgeS001G012082P08LogP3 * (q11EdgeS001G012082P08LogY ^ 2)) = q11EdgeS001G012082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 3 q11EdgeS001G012082P08LogP3 q11EdgeS001G012082P08LogP4 q11EdgeS001G012082P08LogP3_exact hBridge19
theorem q11EdgeS001G012082P08LogP5_exact : (q11EdgeS001G012082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P08LogP5 := by
  have hBridge1 : q11EdgeS001G012082P08LogP5 = N3.frac (39957501990256920215366210118342797226781622593947119478734177113141491253465386569861229970713578808626324401) (410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201) := rfl
  have hBridge2 : q11EdgeS001G012082P08LogP4 = N3.frac (4800413670043829919584025143097054974382240220616277358478441615618768593673664516918721) (1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161) := rfl
  have hBridge3 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt4 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge8 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge10 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge9.trans hBridge8
  have hInt11 : (1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4800413670043829919584025143097054974382240220616277358478441615618768593673664516918721 : Int) * (8323762228993921348081 : Int) * (410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201 : Int) = (39957501990256920215366210118342797226781622593947119478734177113141491253465386569861229970713578808626324401 : Int) * 1953777270932925925705742811128960890034167856536032764665796355998668412712221252580924788161 * 210241653369001740038641 := rfl
  have hBridge15 : (q11EdgeS001G012082P08LogP4 * (q11EdgeS001G012082P08LogY ^ 2)) = N3.frac (39957501990256920215366210118342797226781622593947119478734177113141491253465386569861229970713578808626324401) (410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39957501990256920215366210118342797226781622593947119478734177113141491253465386569861229970713578808626324401 : Int) * 410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201 = (39957501990256920215366210118342797226781622593947119478734177113141491253465386569861229970713578808626324401 : Int) * 410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201 := rfl
  have hBridge19 : (q11EdgeS001G012082P08LogP4 * (q11EdgeS001G012082P08LogY ^ 2)) = q11EdgeS001G012082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 4 q11EdgeS001G012082P08LogP4 q11EdgeS001G012082P08LogP5 q11EdgeS001G012082P08LogP4_exact hBridge19
theorem q11EdgeS001G012082P08LogP6_exact : (q11EdgeS001G012082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P08LogP6 := by
  have hBridge1 : q11EdgeS001G012082P08LogP6 = N3.frac (332596745831449990748380283638569229924067195717367633152063081770159474642929366683168376714235499671533440014520435688425944824481) (86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841) := rfl
  have hBridge2 : q11EdgeS001G012082P08LogP5 = N3.frac (39957501990256920215366210118342797226781622593947119478734177113141491253465386569861229970713578808626324401) (410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201) := rfl
  have hBridge3 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hInt4 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge8 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge10 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge9.trans hBridge8
  have hInt11 : (410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39957501990256920215366210118342797226781622593947119478734177113141491253465386569861229970713578808626324401 : Int) * (8323762228993921348081 : Int) * (86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841 : Int) = (332596745831449990748380283638569229924067195717367633152063081770159474642929366683168376714235499671533440014520435688425944824481 : Int) * 410765363755714411369127557607268549687408217416993158771173761449634728796122728410336451334597149194519914879329201 * 210241653369001740038641 := rfl
  have hBridge15 : (q11EdgeS001G012082P08LogP5 * (q11EdgeS001G012082P08LogY ^ 2)) = N3.frac (332596745831449990748380283638569229924067195717367633152063081770159474642929366683168376714235499671533440014520435688425944824481) (86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332596745831449990748380283638569229924067195717367633152063081770159474642929366683168376714235499671533440014520435688425944824481 : Int) * 86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841 = (332596745831449990748380283638569229924067195717367633152063081770159474642929366683168376714235499671533440014520435688425944824481 : Int) * 86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841 := rfl
  have hBridge19 : (q11EdgeS001G012082P08LogP5 * (q11EdgeS001G012082P08LogY ^ 2)) = q11EdgeS001G012082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08LogY ^ 2) 5 q11EdgeS001G012082P08LogP5 q11EdgeS001G012082P08LogP6 q11EdgeS001G012082P08LogP5_exact hBridge19
def q11EdgeS001G012082P08LogPositive : QI := ⟨((318655164215 : Rat) / 1099511627776), ((318655167727 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082P08LogPositive_exact : logPos q11EdgeS001G012082P08LogArgument q11EdgeS001G012082P08LogK = q11EdgeS001G012082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082P08LogArgument q11EdgeS001G012082P08LogK q11EdgeS001G012082P08LogDown q11EdgeS001G012082P08LogUp q11EdgeS001G012082P08LogY q11EdgeS001G012082P08LogH0 q11EdgeS001G012082P08LogP6 q11EdgeS001G012082P08LogPositive
    q11EdgeS001G012082P08LogDown_exact q11EdgeS001G012082P08LogUp_exact q11EdgeS001G012082P08LogY_exact q11EdgeS001G012082P08LogH0_exact q11EdgeS001G012082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P08LogDown = N3.frac (183643252185) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G012082P08LogUp = N3.frac (734573008741) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P08LogY = N3.frac (-91234654759) (458521159129) := rfl
  have hBridge7 : q11EdgeS001G012082P08LogH0 = N3.frac (1442544712113148878415117453878611003256149809916741806672532664354180290419875326472013591206022868223434695991429650348) (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465) := rfl
  have hBridge8 : q11EdgeS001G012082P08LogP6 = N3.frac (332596745831449990748380283638569229924067195717367633152063081770159474642929366683168376714235499671533440014520435688425944824481) (86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183643252185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183643252184 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458521159129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458521159128 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91234654759 : Int) * 1 < (0 : Int) * 458521159129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91234654758 rfl
  have hBridge16 : q11EdgeS001G012082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082P08LogY) = N3.frac (91234654759) (458521159129) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91234654759) (458521159129))
  have hInt18 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91234654759 : Int) * (1442544712113148878415117453878611003256149809916741806672532664354180290419875326472013591206022868223434695991429650348 : Int) * (652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 : Int) = (-131610068784064183266571307991050180376533452751337413265910440200504064494899680562496573469237254823824016161960205372335864206132 : Int) * 458521159129 * 1423301985413550435394026987109185524666869473349881295142117083422984335278565253941815803874379121959011505056875681465 := rfl
  have hBridge22 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0) = N3.frac (-131610068784064183266571307991050180376533452751337413265910440200504064494899680562496573469237254823824016161960205372335864206132) (652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-131610068784064183266571307991050180376533452751337413265910440200504064494899680562496573469237254823824016161960205372335864206132 : Int) * (652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 : Int) = (-263220137568128366533142615982100360753066905502674826531820880401008128989799361124993146938474509647648032323920410744671728412264 : Int) * 1 * 652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) = N3.frac (-263220137568128366533142615982100360753066905502674826531820880401008128989799361124993146938474509647648032323920410744671728412264) (652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39597882360769898136728651260457369865211142599032998276687462856265027212692554680500556615822607843338515140792212763460418586679380913351301495322489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91234654759 : Int) * (332596745831449990748380283638569229924067195717367633152063081770159474642929366683168376714235499671533440014520435688425944824481 : Int) * (39597882360769898136728651260457369865211142599032998276687462856265027212692554680500556615822607843338515140792212763460418586679380913351301495322489 : Int) = (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079 : Int) * 458521159129 * 86359989222720820015631308038373276309940126350964584335382942441268294093640605018231925407112323612138966513487082246559062232661899655841 := rfl
  have hBridge32 : ((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) = N3.frac (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079) (39597882360769898136728651260457369865211142599032998276687462856265027212692554680500556615822607843338515140792212763460418586679380913351301495322489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458521159129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91234654759 : Int) * (-91234654759 : Int) * (210241653369001740038641 : Int) = (8323762228993921348081 : Int) * 458521159129 * 458521159129 := rfl
  have hBridge37 : (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) = N3.frac (8323762228993921348081) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082P08LogY ^ 2) = (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogY) := pow_two q11EdgeS001G012082P08LogY
  have hBridge39 : (q11EdgeS001G012082P08LogY ^ 2) = N3.frac (8323762228993921348081) (210241653369001740038641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210241653369001740038641 - (8323762228993921348081 : Int) * 1) * (210241653369001740038641 : Int) = (201917891140007818690560 : Int) * 1 * 210241653369001740038641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2)) = N3.frac (201917891140007818690560) (210241653369001740038641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39597882360769898136728651260457369865211142599032998276687462856265027212692554680500556615822607843338515140792212763460418586679380913351301495322489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210241653369001740038641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (38030146604029896165904998810489548155493255441340545033373993994475813072634886478053782738326056412605677285827813981042559742555443805105655371530240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201917891140007818690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079 : Int) * 210241653369001740038641 * (38030146604029896165904998810489548155493255441340545033373993994475813072634886478053782738326056412605677285827813981042559742555443805105655371530240 : Int) = (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079 : Int) * 39597882360769898136728651260457369865211142599032998276687462856265027212692554680500556615822607843338515140792212763460418586679380913351301495322489 * (201917891140007818690560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))) = N3.frac (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079) (38030146604029896165904998810489548155493255441340545033373993994475813072634886478053782738326056412605677285827813981042559742555443805105655371530240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38030146604029896165904998810489548155493255441340545033373993994475813072634886478053782738326056412605677285827813981042559742555443805105655371530240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19015073302014948082952499405244774077746627720670272516686996997237906536317443239026891369163028206302838642913906990521279871277721902552827685765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079 : Int) * (19015073302014948082952499405244774077746627720670272516686996997237906536317443239026891369163028206302838642913906990521279871277721902552827685765120 : Int) = (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079 : Int) * 1 * 38030146604029896165904998810489548155493255441340545033373993994475813072634886478053782738326056412605677285827813981042559742555443805105655371530240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2)))) = N3.frac (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079) (19015073302014948082952499405244774077746627720670272516686996997237906536317443239026891369163028206302838642913906990521279871277721902552827685765120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G012082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G012082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G012082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734573008741 : Int) * 274877906944 - (183643252185 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G012082P08LogUp - q11EdgeS001G012082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734573008740 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183643252185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (734573008740 : Int) = (1 : Int) * 1099511627776 * (183643252185 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082P08LogUp - q11EdgeS001G012082P08LogDown) / q11EdgeS001G012082P08LogDown) = N3.frac (1) (734573008740) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19015073302014948082952499405244774077746627720670272516686996997237906536317443239026891369163028206302838642913906990521279871277721902552827685765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-263220137568128366533142615982100360753066905502674826531820880401008128989799361124993146938474509647648032323920410744671728412264 : Int) * 19015073302014948082952499405244774077746627720670272516686996997237906536317443239026891369163028206302838642913906990521279871277721902552827685765120 - (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079 : Int) * 652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985) * (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 : Int) = (-1771628509787518879789715235765974163383606993317523284628917918410435991444429519509147522727214398903984694684154323910423757668620226932651685825524177 : Int) * 652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 * 19015073302014948082952499405244774077746627720670272516686996997237906536317443239026891369163028206302838642913906990521279871277721902552827685765120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))))) = N3.frac (-1771628509787518879789715235765974163383606993317523284628917918410435991444429519509147522727214398903984694684154323910423757668620226932651685825524177) (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1771628509787518879789715235765974163383606993317523284628917918410435991444429519509147522727214398903984694684154323910423757668620226932651685825524177 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720) * (418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 : Int) = (121403499371467030381974945859391088560668125538941918914606268426843918412704083018903624174277743190709436822165711760936918502215436945546636873403252032647275167999 : Int) * 4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))))) + ((q11EdgeS001G012082P08LogK : Rat) * L2.lo)) = N3.frac (121403499371467030381974945859391088560668125538941918914606268426843918412704083018903624174277743190709436822165711760936918502215436945546636873403252032647275167999) (418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19015073302014948082952499405244774077746627720670272516686996997237906536317443239026891369163028206302838642913906990521279871277721902552827685765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-263220137568128366533142615982100360753066905502674826531820880401008128989799361124993146938474509647648032323920410744671728412264 : Int) * 19015073302014948082952499405244774077746627720670272516686996997237906536317443239026891369163028206302838642913906990521279871277721902552827685765120 + (30344349279899212310302219216207360028842762386391319350909438213890086257420475569761383785789730613154211299848407896983803568199906886355079 : Int) * 652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985) * (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 : Int) = (-1771628495768429512476279148406348885495806659992167062116128378290275536627209668580887809497455089869129151406908703380459309262102978424294704329477679 : Int) * 652614076142428196060171881972411287653361012504133346023119281878139568412337307345465618715491244105843212525725482536583580843985 * 19015073302014948082952499405244774077746627720670272516686996997237906536317443239026891369163028206302838642913906990521279871277721902552827685765120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))))) = N3.frac (-1771628495768429512476279148406348885495806659992167062116128378290275536627209668580887809497455089869129151406908703380459309262102978424294704329477679) (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734573008740 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1771628495768429512476279148406348885495806659992167062116128378290275536627209668580887809497455089869129151406908703380459309262102978424294704329477679 : Int) * 734573008740 + (1 : Int) * 4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720) * (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 : Int) = (-1771628495762449872766538384800787895029224732622071202631996752080158525479319290119758116957786875669074878506622944745149296448943627803930997335739951 : Int) * 4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 * 734573008740 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))))) + ((q11EdgeS001G012082P08LogUp - q11EdgeS001G012082P08LogDown) / q11EdgeS001G012082P08LogDown)) = N3.frac (-1771628495762449872766538384800787895029224732622071202631996752080158525479319290119758116957786875669074878506622944745149296448943627803930997335739951) (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1771628495762449872766538384800787895029224732622071202631996752080158525479319290119758116957786875669074878506622944745149296448943627803930997335739951 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720) * (418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 : Int) = (121403500709001840164725011939289133276696747981002735184374090438195723042646493077473662223910469156507340654010808223275405836103463339773770065470339183172339941121 : Int) * 4392481932765453007162027362611542811959471003474832951354696306361956409889329388215211906276659515655955726513112514810415650265153759489703195411742720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))))) + ((q11EdgeS001G012082P08LogUp - q11EdgeS001G012082P08LogDown) / q11EdgeS001G012082P08LogDown)) + ((q11EdgeS001G012082P08LogK : Rat) * L2.hi)) = N3.frac (121403500709001840164725011939289133276696747981002735184374090438195723042646493077473662223910469156507340654010808223275405836103463339773770065470339183172339941121) (418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318655164215 : Int) * 418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 ≤ (121403499371467030381974945859391088560668125538941918914606268426843918412704083018903624174277743190709436822165711760936918502215436945546636873403252032647275167999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198906055626656634329714346077999097754477761465830301235488617808325382271800996181923141918501491461120791507464045474047530043681396098782622787986214417564354740224 rfl
  have hInt115 : (121403499371467030381974945859391088560668125538941918914606268426843918412704083018903624174277743190709436822165711760936918502215436945546636873403252032647275167999 : Int) * 1099511627776 < ((318655164215 : Int)+1) * 418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219993664829033082692421136959142970341632678166092702090421598176205677936455666970314932029086429267176988196926720174833967364723312714856369084013785582435645259775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))))) + ((q11EdgeS001G012082P08LogK : Rat) * L2.lo))) = N3.frac (318655164215) 1099511627776 := root129_rdn_cert (318655164215 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318655167727 : Int)-1) * 418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 < (121403500709001840164725011939289133276696747981002735184374090438195723042646493077473662223910469156507340654010808223275405836103463339773770065470339183172339941121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77063446994114250892295820512464351787936558543847941252385354982885583717474703527980317551906759208326046181015140227892436767475856887924003264653716200770708176895 rfl
  have hInt119 : (121403500709001840164725011939289133276696747981002735184374090438195723042646493077473662223910469156507340654010808223275405836103463339773770065470339183172339941121 : Int) * 1099511627776 ≤ (318655167727 : Int) * 418899720455689717022135483037142068096110439631923003325910215984531060208256663152238073947587920728297779704390765648881497408404708813638991872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341836273461575466129839662524677716308173881088075062073524861001645476490781959624257756395681161519971733523375625420989060640928851925714988607346283799229291823104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))))) + ((q11EdgeS001G012082P08LogUp - q11EdgeS001G012082P08LogDown) / q11EdgeS001G012082P08LogDown)) + ((q11EdgeS001G012082P08LogK : Rat) * L2.hi))) = N3.frac (318655167727) 1099511627776 := root129_rup_cert (318655167727 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082P08LogPositive.lo = N3.frac (318655164215) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G012082P08LogPositive.hi = N3.frac (318655167727) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318655164215 : Int) * 1099511627776 = (318655164215 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))))) + ((q11EdgeS001G012082P08LogK : Rat) * L2.lo))) = q11EdgeS001G012082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318655167727 : Int) * 1099511627776 = (318655167727 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082P08LogY * q11EdgeS001G012082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P08LogY) * q11EdgeS001G012082P08LogP6) / ((1 : Rat) - (q11EdgeS001G012082P08LogY ^ 2))))) + ((q11EdgeS001G012082P08LogUp - q11EdgeS001G012082P08LogDown) / q11EdgeS001G012082P08LogDown)) + ((q11EdgeS001G012082P08LogK : Rat) * L2.hi))) = q11EdgeS001G012082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082P08LogValue : QI := ⟨((318655164215 : Rat) / 1099511627776), ((318655167727 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082P08LogValue_exact : logI q11EdgeS001G012082P08LogArgument = q11EdgeS001G012082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082P08LogArgument q11EdgeS001G012082P08LogK q11EdgeS001G012082P08LogPositive q11EdgeS001G012082P08LogValue q11EdgeS001G012082P08LogK_exact q11EdgeS001G012082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P08LogArgument = N3.frac (33513044411769377491722718167432717468063841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (33513044411769377491722718167432717468063841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33513044411769377491722718167432717468063840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P08LogPositive.lo = N3.frac (318655164215) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082P08LogPositive.hi = N3.frac (318655167727) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G012082P08LogValue.lo = N3.frac (318655164215) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082P08LogValue.hi = N3.frac (318655167727) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318655164215 : Int) * 1099511627776 = (318655164215 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082P08LogPositive.lo = q11EdgeS001G012082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318655167727 : Int) * 1099511627776 = (318655167727 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G012082P08LogPositive.hi = q11EdgeS001G012082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082P08AtanMagnitude : Rat := ((824376582886550207353 : Rat) / 65900921550000000000)
def q11EdgeS001G012082P08AtanReduced : Rat := ((65900921550000000000 : Rat) / 824376582886550207353)
def q11EdgeS001G012082P08AtanRatio : Rat := ((65900921550000000000 : Rat) / 824376582886550207353)
def q11EdgeS001G012082P08AtanDown : Rat := ((87895302983 : Rat) / 1099511627776)
def q11EdgeS001G012082P08AtanUp : Rat := ((10986912873 : Rat) / 137438953472)
def q11EdgeS001G012082P08AtanIndex : Nat := 0
theorem q11EdgeS001G012082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082P08AtanArgument = q11EdgeS001G012082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082P08AtanArgument = N3.frac (824376582886550207353) (65900921550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65900921550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65900921549999999999 rfl
  have hInt5 : (0 : Int) * 65900921550000000000 ≤ (824376582886550207353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 824376582886550207353 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082P08AtanMagnitude = N3.frac (824376582886550207353) (65900921550000000000) := rfl
  have hInt8 : (65900921550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65900921550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (824376582886550207353 : Int) * 65900921550000000000 = (824376582886550207353 : Int) * 65900921550000000000 := rfl
  have hBridge11 : q11EdgeS001G012082P08AtanArgument = q11EdgeS001G012082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082P08AtanMagnitude = q11EdgeS001G012082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G012082P08AtanMagnitude = N3.frac (824376582886550207353) (65900921550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65900921550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65900921549999999999 rfl
  have hInt5 : (1 : Int) * 65900921550000000000 < (824376582886550207353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 758475661336550207352 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65900921550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65900921550000000000 * (824376582886550207353 : Int) = (65900921550000000000 : Int) * 1 * (824376582886550207353 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082P08AtanMagnitude) = N3.frac (65900921550000000000) (824376582886550207353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082P08AtanReduced = N3.frac (65900921550000000000) (824376582886550207353) := rfl
  have hInt14 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65900921550000000000 : Int) * 824376582886550207353 = (65900921550000000000 : Int) * 824376582886550207353 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082P08AtanMagnitude) = q11EdgeS001G012082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082P08AtanIndex_exact : atIdx q11EdgeS001G012082P08AtanReduced = q11EdgeS001G012082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G012082P08AtanReduced = N3.frac (65900921550000000000) (824376582886550207353) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (824376582886550207353 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824376582886550207352 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65900921550000000000 : Int) * 8 < (1 : Int) * 824376582886550207353 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297169210486550207352 rfl
  have hBridge13 : q11EdgeS001G012082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082P08AtanIndex]
theorem q11EdgeS001G012082P08AtanRatio_exact : (q11EdgeS001G012082P08AtanReduced - (q11EdgeS001G012082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082P08AtanReduced * ((q11EdgeS001G012082P08AtanIndex : Rat) / 4)) = q11EdgeS001G012082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G012082P08AtanReduced = N3.frac (65900921550000000000) (824376582886550207353) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65900921550000000000 : Int) * 1 - (0 : Int) * 824376582886550207353) * (824376582886550207353 : Int) = (65900921550000000000 : Int) * 824376582886550207353 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082P08AtanReduced - ((q11EdgeS001G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (65900921550000000000) (824376582886550207353) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65900921550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 824376582886550207353 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082P08AtanReduced * ((q11EdgeS001G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082P08AtanReduced * ((q11EdgeS001G012082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65900921550000000000 : Int) * 1 * (824376582886550207353 : Int) = (65900921550000000000 : Int) * 824376582886550207353 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P08AtanReduced - ((q11EdgeS001G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P08AtanReduced * ((q11EdgeS001G012082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65900921550000000000) (824376582886550207353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082P08AtanRatio = N3.frac (65900921550000000000) (824376582886550207353) := rfl
  have hInt35 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (824376582886550207353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65900921550000000000 : Int) * 824376582886550207353 = (65900921550000000000 : Int) * 824376582886550207353 := rfl
  have hBridge38 : ((q11EdgeS001G012082P08AtanReduced - ((q11EdgeS001G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P08AtanReduced * ((q11EdgeS001G012082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082P08AtanDown_exact : rdn q11EdgeS001G012082P08AtanRatio = q11EdgeS001G012082P08AtanDown := by
  have hBridge1 : q11EdgeS001G012082P08AtanRatio = N3.frac (65900921550000000000) (824376582886550207353) := rfl
  have hInt2 : 0 < (824376582886550207353 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87895302983 : Int) * 824376582886550207353 ≤ (65900921550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475433781866590566001 rfl
  have hInt4 : (65900921550000000000 : Int) * 1099511627776 < ((87895302983 : Int)+1) * 824376582886550207353 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348942801019959641351 rfl
  have hBridge5 : (rdn q11EdgeS001G012082P08AtanRatio) = N3.frac (87895302983) 1099511627776 := root129_rdn_cert (87895302983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87895302983 : Int) * 1099511627776 = (87895302983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082P08AtanRatio) = q11EdgeS001G012082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082P08AtanUp_exact : rup q11EdgeS001G012082P08AtanRatio = q11EdgeS001G012082P08AtanUp := by
  have hBridge1 : q11EdgeS001G012082P08AtanRatio = N3.frac (65900921550000000000) (824376582886550207353) := rfl
  have hInt2 : 0 < (824376582886550207353 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87895302984 : Int)-1) * 824376582886550207353 < (65900921550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475433781866590566000 rfl
  have hInt4 : (65900921550000000000 : Int) * 1099511627776 ≤ (87895302984 : Int) * 824376582886550207353 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348942801019959641352 rfl
  have hBridge5 : (rup q11EdgeS001G012082P08AtanRatio) = N3.frac (87895302984) 1099511627776 := root129_rup_cert (87895302984 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P08AtanUp = N3.frac (10986912873) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87895302984 : Int) * 137438953472 = (10986912873 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082P08AtanRatio) = q11EdgeS001G012082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082P08AtanH0 : Rat := ((8928509056220940985157806537021408957758290414894147763724216519223294744140467735731187339355278302125945496117793984117493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G012082P08AtanH1 : Rat := ((2457648592798474075793493669750289275520422581676226750507667032590866931712513018068319346721747323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G012082P08AtanH2 : Rat := ((1218863627785951189851474872599912176792957858292272585934502617280160001813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G012082P08AtanH3 : Rat := ((143973268538575578131171129414802794149660940157919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G012082P08AtanH4 : Rat := ((13228653757182660603483335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G012082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P08AtanP1 : Rat := ((7725584286473368698289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G012082P08AtanP2 : Rat := ((59684652567404229350195624897827822311527521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G012082P08AtanP3 : Rat := ((461098814018360516371474672615784290868924887765390379654969111569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G012082P08AtanP4 : Rat := ((3562257752091752266136783492388176472450085643038051494560421736196043442027920340405441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G012082P08AtanP5 : Rat := ((27520522513927986252548796512492531864368507999867088837806298593964008432626235793760897544431635376662990449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G012082P08AtanP6 : Rat := ((212612116289138620646966218509780017877291761452508446546824509957516527412418730583878827305879603805545189909164926411485169641761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G012082P08AtanH6_exact : hsum (-q11EdgeS001G012082P08AtanDown ^ 2) 6 0 = q11EdgeS001G012082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge8 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (-7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082P08AtanH5_exact : hsum (-q11EdgeS001G012082P08AtanDown ^ 2) 5 1 = q11EdgeS001G012082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge8 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (-7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7725584286473368698289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH6)) = q11EdgeS001G012082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P08AtanDown ^ 2) 5 0 q11EdgeS001G012082P08AtanH6 q11EdgeS001G012082P08AtanH5 q11EdgeS001G012082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_395eca9ae0ff6ec0 : q11EdgeS001G012082P08AtanH4 = N3.frac (13228653757182660603483335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanH4_exact : hsum (-q11EdgeS001G012082P08AtanDown ^ 2) 4 2 = q11EdgeS001G012082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge8 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (-7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P08AtanH4 = N3.frac (13228653757182660603483335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_395eca9ae0ff6ec0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7725584286473368698289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7725584286473368698289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH5) = N3.frac (-7725584286473368698289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7725584286473368698289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13228653757182660603483335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH5)) = N3.frac (13228653757182660603483335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13228653757182660603483335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13228653757182660603483335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH5)) = q11EdgeS001G012082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P08AtanDown ^ 2) 4 1 q11EdgeS001G012082P08AtanH5 q11EdgeS001G012082P08AtanH4 q11EdgeS001G012082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be03f617ddc6ad48 : q11EdgeS001G012082P08AtanH3 = N3.frac (143973268538575578131171129414802794149660940157919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanH3_exact : hsum (-q11EdgeS001G012082P08AtanDown ^ 2) 3 3 = q11EdgeS001G012082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge8 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (-7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P08AtanH3 = N3.frac (143973268538575578131171129414802794149660940157919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be03f617ddc6ad48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P08AtanH4 = N3.frac (13228653757182660603483335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_395eca9ae0ff6ec0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7725584286473368698289 : Int) * (13228653757182660603483335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-102199079597687252999095574872746399468054513815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH4) = N3.frac (-102199079597687252999095574872746399468054513815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-102199079597687252999095574872746399468054513815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143973268538575578131171129414802794149660940157919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH4)) = N3.frac (143973268538575578131171129414802794149660940157919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143973268538575578131171129414802794149660940157919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143973268538575578131171129414802794149660940157919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH4)) = q11EdgeS001G012082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P08AtanDown ^ 2) 3 2 q11EdgeS001G012082P08AtanH4 q11EdgeS001G012082P08AtanH3 q11EdgeS001G012082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a6a169c6bad3a13 : q11EdgeS001G012082P08AtanH2 = N3.frac (1218863627785951189851474872599912176792957858292272585934502617280160001813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanH2_exact : hsum (-q11EdgeS001G012082P08AtanDown ^ 2) 2 4 = q11EdgeS001G012082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge8 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (-7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P08AtanH2 = N3.frac (1218863627785951189851474872599912176792957858292272585934502617280160001813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a6a169c6bad3a13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P08AtanH3 = N3.frac (143973268538575578131171129414802794149660940157919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be03f617ddc6ad48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7725584286473368698289 : Int) * (143973268538575578131171129414802794149660940157919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1112277621093830109950059082986070935097696448506270408754096043125100591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH3) = N3.frac (-1112277621093830109950059082986070935097696448506270408754096043125100591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1112277621093830109950059082986070935097696448506270408754096043125100591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218863627785951189851474872599912176792957858292272585934502617280160001813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH3)) = N3.frac (1218863627785951189851474872599912176792957858292272585934502617280160001813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218863627785951189851474872599912176792957858292272585934502617280160001813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218863627785951189851474872599912176792957858292272585934502617280160001813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH3)) = q11EdgeS001G012082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P08AtanDown ^ 2) 2 3 q11EdgeS001G012082P08AtanH3 q11EdgeS001G012082P08AtanH2 q11EdgeS001G012082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_79d6dec2d05f2316 : q11EdgeS001G012082P08AtanH1 = N3.frac (2457648592798474075793493669750289275520422581676226750507667032590866931712513018068319346721747323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanH1_exact : hsum (-q11EdgeS001G012082P08AtanDown ^ 2) 1 5 = q11EdgeS001G012082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge8 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (-7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P08AtanH1 = N3.frac (2457648592798474075793493669750289275520422581676226750507667032590866931712513018068319346721747323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79d6dec2d05f2316
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P08AtanH2 = N3.frac (1218863627785951189851474872599912176792957858292272585934502617280160001813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a6a169c6bad3a13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7725584286473368698289 : Int) * (1218863627785951189851474872599912176792957858292272585934502617280160001813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9416433690177069372756400875543416845701141645707198781166024443796851564126817208201863689997957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH2) = N3.frac (-9416433690177069372756400875543416845701141645707198781166024443796851564126817208201863689997957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9416433690177069372756400875543416845701141645707198781166024443796851564126817208201863689997957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457648592798474075793493669750289275520422581676226750507667032590866931712513018068319346721747323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH2)) = N3.frac (2457648592798474075793493669750289275520422581676226750507667032590866931712513018068319346721747323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457648592798474075793493669750289275520422581676226750507667032590866931712513018068319346721747323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457648592798474075793493669750289275520422581676226750507667032590866931712513018068319346721747323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH2)) = q11EdgeS001G012082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P08AtanDown ^ 2) 1 4 q11EdgeS001G012082P08AtanH2 q11EdgeS001G012082P08AtanH1 q11EdgeS001G012082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d0839cccb39fc98a : q11EdgeS001G012082P08AtanH0 = N3.frac (8928509056220940985157806537021408957758290414894147763724216519223294744140467735731187339355278302125945496117793984117493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanH0_exact : hsum (-q11EdgeS001G012082P08AtanDown ^ 2) 0 6 = q11EdgeS001G012082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge8 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (-7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P08AtanH0 = N3.frac (8928509056220940985157806537021408957758290414894147763724216519223294744140467735731187339355278302125945496117793984117493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0839cccb39fc98a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P08AtanH1 = N3.frac (2457648592798474075793493669750289275520422581676226750507667032590866931712513018068319346721747323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79d6dec2d05f2316
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7725584286473368698289 : Int) * (2457648592798474075793493669750289275520422581676226750507667032590866931712513018068319346721747323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18986771350197277999953393969027186794140157259111708234018151190049266147887003660533809760399283799458994767776080430347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH1) = N3.frac (-18986771350197277999953393969027186794140157259111708234018151190049266147887003660533809760399283799458994767776080430347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18986771350197277999953393969027186794140157259111708234018151190049266147887003660533809760399283799458994767776080430347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928509056220940985157806537021408957758290414894147763724216519223294744140467735731187339355278302125945496117793984117493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH1)) = N3.frac (8928509056220940985157806537021408957758290414894147763724216519223294744140467735731187339355278302125945496117793984117493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928509056220940985157806537021408957758290414894147763724216519223294744140467735731187339355278302125945496117793984117493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928509056220940985157806537021408957758290414894147763724216519223294744140467735731187339355278302125945496117793984117493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P08AtanDown ^ 2)) * q11EdgeS001G012082P08AtanH1)) = q11EdgeS001G012082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P08AtanDown ^ 2) 0 5 q11EdgeS001G012082P08AtanH1 q11EdgeS001G012082P08AtanH0 q11EdgeS001G012082P08AtanH1_exact hBridge33
theorem q11EdgeS001G012082P08AtanP0_exact : (q11EdgeS001G012082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31e9712e4713b8a9 : q11EdgeS001G012082P08AtanP1 = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanP1_exact : (q11EdgeS001G012082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G012082P08AtanP1 = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31e9712e4713b8a9
  have hBridge2 : q11EdgeS001G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge10 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7725584286473368698289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P08AtanP0 * (q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7725584286473368698289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7725584286473368698289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P08AtanP0 * (q11EdgeS001G012082P08AtanDown ^ 2)) = q11EdgeS001G012082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08AtanDown ^ 2) 0 q11EdgeS001G012082P08AtanP0 q11EdgeS001G012082P08AtanP1 q11EdgeS001G012082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fad7e9e16a4b9b9d : q11EdgeS001G012082P08AtanP2 = N3.frac (59684652567404229350195624897827822311527521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanP2_exact : (q11EdgeS001G012082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G012082P08AtanP2 = N3.frac (59684652567404229350195624897827822311527521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fad7e9e16a4b9b9d
  have hBridge2 : q11EdgeS001G012082P08AtanP1 = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31e9712e4713b8a9
  have hBridge3 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge10 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7725584286473368698289 : Int) * (7725584286473368698289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (59684652567404229350195624897827822311527521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P08AtanP1 * (q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (59684652567404229350195624897827822311527521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59684652567404229350195624897827822311527521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (59684652567404229350195624897827822311527521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P08AtanP1 * (q11EdgeS001G012082P08AtanDown ^ 2)) = q11EdgeS001G012082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08AtanDown ^ 2) 1 q11EdgeS001G012082P08AtanP1 q11EdgeS001G012082P08AtanP2 q11EdgeS001G012082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3b184d311bb6cdf0 : q11EdgeS001G012082P08AtanP3 = N3.frac (461098814018360516371474672615784290868924887765390379654969111569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanP3_exact : (q11EdgeS001G012082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G012082P08AtanP3 = N3.frac (461098814018360516371474672615784290868924887765390379654969111569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b184d311bb6cdf0
  have hBridge2 : q11EdgeS001G012082P08AtanP2 = N3.frac (59684652567404229350195624897827822311527521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fad7e9e16a4b9b9d
  have hBridge3 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge10 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59684652567404229350195624897827822311527521 : Int) * (7725584286473368698289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (461098814018360516371474672615784290868924887765390379654969111569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P08AtanP2 * (q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (461098814018360516371474672615784290868924887765390379654969111569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (461098814018360516371474672615784290868924887765390379654969111569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (461098814018360516371474672615784290868924887765390379654969111569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P08AtanP2 * (q11EdgeS001G012082P08AtanDown ^ 2)) = q11EdgeS001G012082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08AtanDown ^ 2) 2 q11EdgeS001G012082P08AtanP2 q11EdgeS001G012082P08AtanP3 q11EdgeS001G012082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9913c8473d485e3d : q11EdgeS001G012082P08AtanP4 = N3.frac (3562257752091752266136783492388176472450085643038051494560421736196043442027920340405441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanP4_exact : (q11EdgeS001G012082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G012082P08AtanP4 = N3.frac (3562257752091752266136783492388176472450085643038051494560421736196043442027920340405441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9913c8473d485e3d
  have hBridge2 : q11EdgeS001G012082P08AtanP3 = N3.frac (461098814018360516371474672615784290868924887765390379654969111569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b184d311bb6cdf0
  have hBridge3 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge10 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (461098814018360516371474672615784290868924887765390379654969111569 : Int) * (7725584286473368698289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3562257752091752266136783492388176472450085643038051494560421736196043442027920340405441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P08AtanP3 * (q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (3562257752091752266136783492388176472450085643038051494560421736196043442027920340405441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3562257752091752266136783492388176472450085643038051494560421736196043442027920340405441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3562257752091752266136783492388176472450085643038051494560421736196043442027920340405441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P08AtanP3 * (q11EdgeS001G012082P08AtanDown ^ 2)) = q11EdgeS001G012082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08AtanDown ^ 2) 3 q11EdgeS001G012082P08AtanP3 q11EdgeS001G012082P08AtanP4 q11EdgeS001G012082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_37b99b5f4cc97256 : q11EdgeS001G012082P08AtanP5 = N3.frac (27520522513927986252548796512492531864368507999867088837806298593964008432626235793760897544431635376662990449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanP5_exact : (q11EdgeS001G012082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G012082P08AtanP5 = N3.frac (27520522513927986252548796512492531864368507999867088837806298593964008432626235793760897544431635376662990449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37b99b5f4cc97256
  have hBridge2 : q11EdgeS001G012082P08AtanP4 = N3.frac (3562257752091752266136783492388176472450085643038051494560421736196043442027920340405441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9913c8473d485e3d
  have hBridge3 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge10 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3562257752091752266136783492388176472450085643038051494560421736196043442027920340405441 : Int) * (7725584286473368698289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27520522513927986252548796512492531864368507999867088837806298593964008432626235793760897544431635376662990449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P08AtanP4 * (q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (27520522513927986252548796512492531864368507999867088837806298593964008432626235793760897544431635376662990449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27520522513927986252548796512492531864368507999867088837806298593964008432626235793760897544431635376662990449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27520522513927986252548796512492531864368507999867088837806298593964008432626235793760897544431635376662990449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P08AtanP4 * (q11EdgeS001G012082P08AtanDown ^ 2)) = q11EdgeS001G012082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08AtanDown ^ 2) 4 q11EdgeS001G012082P08AtanP4 q11EdgeS001G012082P08AtanP5 q11EdgeS001G012082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1fe636b4a487a0da : q11EdgeS001G012082P08AtanP6 = N3.frac (212612116289138620646966218509780017877291761452508446546824509957516527412418730583878827305879603805545189909164926411485169641761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanP6_exact : (q11EdgeS001G012082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G012082P08AtanP6 = N3.frac (212612116289138620646966218509780017877291761452508446546824509957516527412418730583878827305879603805545189909164926411485169641761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1fe636b4a487a0da
  have hBridge2 : q11EdgeS001G012082P08AtanP5 = N3.frac (27520522513927986252548796512492531864368507999867088837806298593964008432626235793760897544431635376662990449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37b99b5f4cc97256
  have hBridge3 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87895302983 : Int) * (87895302983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7725584286473368698289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P08AtanDown ^ 2) = (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanDown) := pow_two q11EdgeS001G012082P08AtanDown
  have hBridge10 : (q11EdgeS001G012082P08AtanDown ^ 2) = N3.frac (7725584286473368698289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27520522513927986252548796512492531864368507999867088837806298593964008432626235793760897544431635376662990449 : Int) * (7725584286473368698289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (212612116289138620646966218509780017877291761452508446546824509957516527412418730583878827305879603805545189909164926411485169641761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P08AtanP5 * (q11EdgeS001G012082P08AtanDown ^ 2)) = N3.frac (212612116289138620646966218509780017877291761452508446546824509957516527412418730583878827305879603805545189909164926411485169641761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212612116289138620646966218509780017877291761452508446546824509957516527412418730583878827305879603805545189909164926411485169641761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (212612116289138620646966218509780017877291761452508446546824509957516527412418730583878827305879603805545189909164926411485169641761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P08AtanP5 * (q11EdgeS001G012082P08AtanDown ^ 2)) = q11EdgeS001G012082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P08AtanDown ^ 2) 5 q11EdgeS001G012082P08AtanP5 q11EdgeS001G012082P08AtanP6 q11EdgeS001G012082P08AtanP5_exact hBridge19
def q11EdgeS001G012082P08AtanSeries : QI := ⟨((12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Rat) / (45045 * 2 ^ 520)), ((12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082P08AtanShifted : QI := ⟨((12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Rat) / (45045 * 2 ^ 520)), ((12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082P08AtanPositive : QI := ⟨((4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G012082P08AtanValue : QI := ⟨((1639400038847 : Rat) / 1099511627776), ((1639400038849 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_da3c3b924bec6452 : q11EdgeS001G012082P08AtanSeries.lo = N3.frac (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0bba439bd687131 : q11EdgeS001G012082P08AtanSeries.hi = N3.frac (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanSeries_exact : atser q11EdgeS001G012082P08AtanRatio = q11EdgeS001G012082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082P08AtanRatio q11EdgeS001G012082P08AtanDown q11EdgeS001G012082P08AtanUp q11EdgeS001G012082P08AtanH0 q11EdgeS001G012082P08AtanP6 q11EdgeS001G012082P08AtanSeries
    q11EdgeS001G012082P08AtanDown_exact q11EdgeS001G012082P08AtanUp_exact q11EdgeS001G012082P08AtanH0_exact q11EdgeS001G012082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P08AtanDown = N3.frac (87895302983) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082P08AtanUp = N3.frac (10986912873) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G012082P08AtanH0 = N3.frac (8928509056220940985157806537021408957758290414894147763724216519223294744140467735731187339355278302125945496117793984117493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0839cccb39fc98a
  have hBridge7 : q11EdgeS001G012082P08AtanP6 = N3.frac (212612116289138620646966218509780017877291761452508446546824509957516527412418730583878827305879603805545189909164926411485169641761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1fe636b4a487a0da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87895302983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87895302983 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (87895302983 : Int) * (8928509056220940985157806537021408957758290414894147763724216519223294744140467735731187339355278302125945496117793984117493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (784774008682998988879807911639194746699715184497225893566111907411425135367737875543428686234965826245645792406617752491581737105381619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanH0) = N3.frac (784774008682998988879807911639194746699715184497225893566111907411425135367737875543428686234965826245645792406617752491581737105381619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87895302983 : Int) * (212612116289138620646966218509780017877291761452508446546824509957516527412418730583878827305879603805545189909164926411485169641761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18687606379090668693851795255682897420003715888357990074599800399246415635144569321534278021409021393808394282564325455454387916673736664673063 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanP6) = N3.frac (18687606379090668693851795255682897420003715888357990074599800399246415635144569321534278021409021393808394282564325455454387916673736664673063) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18687606379090668693851795255682897420003715888357990074599800399246415635144569321534278021409021393808394282564325455454387916673736664673063 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18687606379090668693851795255682897420003715888357990074599800399246415635144569321534278021409021393808394282564325455454387916673736664673063 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanP6) / (13 : Rat)) = N3.frac (18687606379090668693851795255682897420003715888357990074599800399246415635144569321534278021409021393808394282564325455454387916673736664673063) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((784774008682998988879807911639194746699715184497225893566111907411425135367737875543428686234965826245645792406617752491581737105381619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18687606379090668693851795255682897420003715888357990074599800399246415635144569321534278021409021393808394282564325455454387916673736664673063 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanH0) - ((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanP6) / (13 : Rat))) = N3.frac (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((784774008682998988879807911639194746699715184497225893566111907411425135367737875543428686234965826245645792406617752491581737105381619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18687606379090668693851795255682897420003715888357990074599800399246415635144569321534278021409021393808394282564325455454387916673736664673063 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12333536301571649401396079154540076245726876690530911300038668991463764903383839863369809655537660734504082285502372346324812090950312568379497810395017882489567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanH0) + ((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanP6) / (13 : Rat))) = N3.frac (12333536301571649401396079154540076245726876690530911300038668991463764903383839863369809655537660734504082285502372346324812090950312568379497810395017882489567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10986912873 : Int) * 1099511627776 - (87895302983 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G012082P08AtanUp - q11EdgeS001G012082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12333536301571649401396079154540076245726876690530911300038668991463764903383839863369809655537660734504082285502372346324812090950312568379497810395017882489567 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanH0) + ((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P08AtanUp - q11EdgeS001G012082P08AtanDown)) = N3.frac (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082P08AtanSeries.lo = N3.frac (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da3c3b924bec6452
  have hBridge52 : q11EdgeS001G012082P08AtanSeries.hi = N3.frac (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0bba439bd687131
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanH0) - ((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanP6) / (13 : Rat))) = q11EdgeS001G012082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanH0) + ((q11EdgeS001G012082P08AtanDown * q11EdgeS001G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P08AtanUp - q11EdgeS001G012082P08AtanDown)) = q11EdgeS001G012082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_590f5f18388fedff : q11EdgeS001G012082P08AtanShifted.lo = N3.frac (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2337ce4a8ffc8732 : q11EdgeS001G012082P08AtanShifted.hi = N3.frac (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanShifted_exact : atanS q11EdgeS001G012082P08AtanReduced = q11EdgeS001G012082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082P08AtanReduced q11EdgeS001G012082P08AtanRatio q11EdgeS001G012082P08AtanIndex q11EdgeS001G012082P08AtanSeries q11EdgeS001G012082P08AtanShifted
    q11EdgeS001G012082P08AtanIndex_exact q11EdgeS001G012082P08AtanRatio_exact q11EdgeS001G012082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P08AtanSeries.lo = N3.frac (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da3c3b924bec6452
  have hBridge5 : q11EdgeS001G012082P08AtanSeries.hi = N3.frac (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0bba439bd687131
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082P08AtanSeries.lo) = N3.frac (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082P08AtanSeries.hi) = N3.frac (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082P08AtanShifted.lo = N3.frac (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_590f5f18388fedff
  have hBridge17 : q11EdgeS001G012082P08AtanShifted.hi = N3.frac (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2337ce4a8ffc8732
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082P08AtanSeries.lo) = q11EdgeS001G012082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082P08AtanSeries.hi) = q11EdgeS001G012082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cfc8ed53ba528c42 : q11EdgeS001G012082P08AtanPositive.lo = N3.frac (4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a404f1eeb3e096a : q11EdgeS001G012082P08AtanPositive.hi = N3.frac (4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P08AtanPositive_exact : atanP q11EdgeS001G012082P08AtanMagnitude = q11EdgeS001G012082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082P08AtanMagnitude q11EdgeS001G012082P08AtanReduced q11EdgeS001G012082P08AtanShifted q11EdgeS001G012082P08AtanPositive
    q11EdgeS001G012082P08AtanReduced_exact q11EdgeS001G012082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P08AtanMagnitude = N3.frac (824376582886550207353) (65900921550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65900921550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65900921549999999999 rfl
  have hInt7 : (1 : Int) * 65900921550000000000 < (824376582886550207353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 758475661336550207352 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082P08AtanShifted.lo = N3.frac (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_590f5f18388fedff
  have hBridge24 : q11EdgeS001G012082P08AtanShifted.hi = N3.frac (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2337ce4a8ffc8732
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12333536301712268564845063024602660292942909866773356903375012616954215628630164733344945997895979922916577281343266750437175852278638022443971351206639723467487 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P08AtanShifted.hi) = N3.frac (4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12333536301571519896283872056206027852785754808051790674287562670592547926767073085709458103672262501957393920984113254152433920174906269471235261399931698162977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P08AtanShifted.lo) = N3.frac (4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082P08AtanPositive.lo = N3.frac (4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfc8ed53ba528c42
  have hBridge46 : q11EdgeS001G012082P08AtanPositive.hi = N3.frac (4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a404f1eeb3e096a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P08AtanShifted.hi) = q11EdgeS001G012082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P08AtanShifted.lo) = q11EdgeS001G012082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082P08AtanValue_exact : atanI q11EdgeS001G012082P08AtanArgument = q11EdgeS001G012082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082P08AtanArgument q11EdgeS001G012082P08AtanMagnitude q11EdgeS001G012082P08AtanPositive q11EdgeS001G012082P08AtanValue
    q11EdgeS001G012082P08AtanMagnitude_exact q11EdgeS001G012082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P08AtanArgument = N3.frac (824376582886550207353) (65900921550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65900921550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65900921549999999999 rfl
  have hInt7 : (0 : Int) * 65900921550000000000 ≤ (824376582886550207353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 824376582886550207353 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P08AtanPositive.lo = N3.frac (4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfc8ed53ba528c42
  have hBridge10 : q11EdgeS001G012082P08AtanPositive.hi = N3.frac (4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a404f1eeb3e096a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1639400038847 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269958833747634003502933426744117561506165094385270577684932267875895998672815043385122987504452618900774598036286996764490100701346420860119814793046144960112748749737951232 rfl
  have hInt13 : (4397031059663957056495443200964416889777936164021329523473022075515297821465179681158299825749542062221686537048949838882557473106773422132339879929653963341417339933978030557 : Int) * 1099511627776 < ((1639400038847 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2679038764906000207191949171127866514725807724894926491160564925641910938508156263109215038671954436276459215694231871207713725720841729741623855712222693439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G012082P08AtanPositive.lo) = N3.frac (1639400038847) 1099511627776 := root129_rdn_cert (1639400038847 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1639400038849 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 272674769010673160373258465372770508651897106359952343474863296375835593176448726069133018803673605606716607536614246303294704047945939919128889481125947065878453218101428223 rfl
  have hInt17 : (4397031059666641624315691861908365458631038931249610918865768127858648340307467234257608218769486939142936596327307183459528960399450441081818820696566921788985346311406718499 : Int) * 1099511627776 ≤ (1639400038849 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2676322829642961050321624132499213567580075712920244725370633897141971344004522580425205007372733449570517206193904621668909122374242210682614781024142891334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G012082P08AtanPositive.hi) = N3.frac (1639400038849) 1099511627776 := root129_rup_cert (1639400038849 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082P08AtanValue.lo = N3.frac (1639400038847) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G012082P08AtanValue.hi = N3.frac (1639400038849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639400038847 : Int) * 1099511627776 = (1639400038847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082P08AtanPositive.lo) = q11EdgeS001G012082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639400038849 : Int) * 1099511627776 = (1639400038849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082P08AtanPositive.hi) = q11EdgeS001G012082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082P08 : EV := ⟨⟨((-233081373883 : Rat) / 274877906944), ((-932325493507 : Rat) / 1099511627776)⟩, ⟨((318655164215 : Rat) / 2199023255552), ((318655167727 : Rat) / 2199023255552)⟩, ⟨((1639400038847 : Rat) / 1099511627776), ((1639400038849 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G012082P08AtU_exact : edge q11EdgeS001G012082P08U q11EdgeS001G012082Y = q11EdgeS001G012082P08 := by
  refine q11Edge082_exact q11EdgeS001G012082P08U q11EdgeS001G012082Y q11EdgeS001G012082P08LogArgument q11EdgeS001G012082P08AtanArgument q11EdgeS001G012082P08LogValue q11EdgeS001G012082P08AtanValue q11EdgeS001G012082P08
    q11EdgeS001G012082P08LogArgument_exact q11EdgeS001G012082P08AtanArgument_exact q11EdgeS001G012082P08LogValue_exact q11EdgeS001G012082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P08U = N3.frac (5770636080205851451471) (5008115926149227645000) := rfl
  have hBridge5 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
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
  have hInt17 : 0 < (5008115926149227645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5008115926149227644999 rfl
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (5770636080205851451471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5770636080205851451471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082P08LogValue.lo = N3.frac (318655164215) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082P08LogValue.hi = N3.frac (318655167727) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318655164215 : Int) * (2199023255552 : Int) = (318655164215 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.lo) = N3.frac (318655164215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318655167727 : Int) * (2199023255552 : Int) = (318655167727 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.hi) = N3.frac (318655167727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082P08AtanValue.lo = N3.frac (1639400038847) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G012082P08AtanValue.hi = N3.frac (1639400038849) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318655164215 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880368091337 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880368091337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5770636080205851451471 : Int) * (-1880368091337 : Int) * (11012963388102494182878258135040000 : Int) = (-10850919951937104139861475351006727 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10850919951937104139861475351006727) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (1639400038847 : Int) * (8603877646955073580373639168 : Int) = (1181665333506033900265546875 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082P08AtanValue.lo) = N3.frac (1181665333506033900265546875) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10850919951937104139861475351006727 : Int) * 8603877646955073580373639168 + (1181665333506033900265546875 : Int) * 11012963388102494182878258135040000) * (11012963388102494182878258135040000 : Int) = (-9338388325049380747521575351006727 : Int) * 11012963388102494182878258135040000 * 8603877646955073580373639168 := rfl
  have hBridge57 : ((q11EdgeS001G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P08AtanValue.lo)) = N3.frac (-9338388325049380747521575351006727) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318655167727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880368087825 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880368087825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440518535524099767315130325401600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5770636080205851451471 : Int) * (-1880368087825 : Int) * (440518535524099767315130325401600 : Int) = (-434036797266825209047141002137623 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.hi) - (1 : Rat))) = N3.frac (-434036797266825209047141002137623) (440518535524099767315130325401600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (1639400038849 : Int) * (8603877646955073580373639168 : Int) = (1181665333507475482924453125 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082P08AtanValue.hi) = N3.frac (1181665333507475482924453125) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440518535524099767315130325401600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440518535524099767315130325401600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-434036797266825209047141002137623 : Int) * 8603877646955073580373639168 + (1181665333507475482924453125 : Int) * 440518535524099767315130325401600) * (440518535524099767315130325401600 : Int) = (-373535532191242464321409002137623 : Int) * 440518535524099767315130325401600 * 8603877646955073580373639168 := rfl
  have hBridge77 : ((q11EdgeS001G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P08AtanValue.hi)) = N3.frac (-373535532191242464321409002137623) (440518535524099767315130325401600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012963388102494182878258135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-932325495532 : Int) * 11012963388102494182878258135040000 ≤ (-9338388325049380747521575351006727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8992700968876453914933208545230848 rfl
  have hInt80 : (-9338388325049380747521575351006727 : Int) * 1099511627776 < ((-932325495532 : Int)+1) * 11012963388102494182878258135040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2020262419226040267945049589809151 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P08AtanValue.lo))) = N3.frac (-932325495532) 1099511627776 := root129_rdn_cert (-932325495532 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440518535524099767315130325401600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-932325493507 : Int)-1) * 440518535524099767315130325401600 < (-373535532191242464321409002137623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160294911580833599185619991396351 rfl
  have hInt84 : (-373535532191242464321409002137623 : Int) * 1099511627776 ≤ (-932325493507 : Int) * 440518535524099767315130325401600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280223623943266168129510334005248 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P08AtanValue.hi))) = N3.frac (-932325493507) 1099511627776 := root129_rup_cert (-932325493507 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082P08.g.lo = N3.frac (-233081373883) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-932325495532 : Int) * 274877906944 = (-233081373883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P08AtanValue.lo))) = q11EdgeS001G012082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082P08.g.hi = N3.frac (-932325493507) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-932325493507 : Int) * 1099511627776 = (-932325493507 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P08AtanValue.hi))) = q11EdgeS001G012082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082P08.l.lo = N3.frac (318655164215) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318655164215 : Int) * 2199023255552 = (318655164215 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.lo) = q11EdgeS001G012082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082P08.l.hi = N3.frac (318655167727) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318655167727 : Int) * 2199023255552 = (318655167727 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P08LogValue.hi) = q11EdgeS001G012082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082P08.a.lo = N3.frac (1639400038847) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1639400038847 : Int) * 1099511627776 = (1639400038847 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G012082P08AtanValue.lo = q11EdgeS001G012082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082P08.a.hi = N3.frac (1639400038849) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1639400038849 : Int) * 1099511627776 = (1639400038849 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G012082P08AtanValue.hi = q11EdgeS001G012082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082P08_exact : edge (q11EdgeS001G012082X - pinnedEdge 8) q11EdgeS001G012082Y = q11EdgeS001G012082P08 := by
  rw [q11EdgeS001G012082P08U_exact]
  exact q11EdgeS001G012082P08AtU_exact

end Li2Lean.P0.Q11Data
end
