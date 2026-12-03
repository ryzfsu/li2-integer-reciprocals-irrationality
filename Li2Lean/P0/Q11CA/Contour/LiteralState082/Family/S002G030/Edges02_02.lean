/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082P02U : Rat := ((594283491556876164581 : Rat) / 314755472843930845000)
def q11EdgeS002G030082P02LogArgument : Rat := ((356869094943549748676541777220444998905561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082P02AtanArgument : Rat := ((594283491556876164581 : Rat) / 60796600287500000000)
theorem q11EdgeS002G030082P02U_exact : q11EdgeS002G030082X - pinnedEdge 2 = q11EdgeS002G030082P02U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 32 - (16 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (594283491556876164581 : Int) * 314755472843930845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G030082X - pinnedEdge 2) = N3.frac (594283491556876164581) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082P02U = N3.frac (594283491556876164581) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (594283491556876164581 : Int) * 314755472843930845000 = (594283491556876164581 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X - pinnedEdge 2) = q11EdgeS002G030082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082P02LogArgument_exact : q11EdgeS002G030082P02U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082P02LogArgument := by
  have hBridge1 : q11EdgeS002G030082P02U = N3.frac (594283491556876164581) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594283491556876164581 : Int) * (594283491556876164581 : Int) * (99071007685206487618886951142414025000000 : Int) = (353172868337031703593885527220444998905561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082P02U * q11EdgeS002G030082P02U) = N3.frac (353172868337031703593885527220444998905561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02U ^ 2) = (q11EdgeS002G030082P02U * q11EdgeS002G030082P02U) := pow_two q11EdgeS002G030082P02U
  have hBridge8 : (q11EdgeS002G030082P02U ^ 2) = N3.frac (353172868337031703593885527220444998905561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((353172868337031703593885527220444998905561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (356869094943549748676541777220444998905561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082P02U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (356869094943549748676541777220444998905561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082P02LogArgument = N3.frac (356869094943549748676541777220444998905561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356869094943549748676541777220444998905561 : Int) * 99071007685206487618886951142414025000000 = (356869094943549748676541777220444998905561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082P02U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082P02AtanArgument_exact : q11EdgeS002G030082P02U / q11EdgeS002G030082Y = q11EdgeS002G030082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G030082P02U = N3.frac (594283491556876164581) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (594283491556876164581 : Int) * 62951094568786169 * (60796600287500000000 : Int) = (594283491556876164581 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082P02U / q11EdgeS002G030082Y) = N3.frac (594283491556876164581) (60796600287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082P02AtanArgument = N3.frac (594283491556876164581) (60796600287500000000) := rfl
  have hInt10 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (594283491556876164581 : Int) * 60796600287500000000 = (594283491556876164581 : Int) * 60796600287500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082P02U / q11EdgeS002G030082Y) = q11EdgeS002G030082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082P02LogK : Int := 2
def q11EdgeS002G030082P02LogDown : Rat := ((61884546349 : Rat) / 68719476736)
def q11EdgeS002G030082P02LogUp : Rat := ((990152741585 : Rat) / 1099511627776)
def q11EdgeS002G030082P02LogY : Rat := ((-6834930387 : Rat) / 130604023085)
theorem q11EdgeS002G030082P02LogK_exact : logRed q11EdgeS002G030082P02LogArgument = q11EdgeS002G030082P02LogK := by
  have hBridge1 : q11EdgeS002G030082P02LogArgument = N3.frac (356869094943549748676541777220444998905561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22391558382921811442130339643453066247959 : Int) * 356869094943549748676541777220444998905561 + (80657857038050236907000972978812646895186 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082P02LogArgument.num = (356869094943549748676541777220444998905561 : Int) ∧ q11EdgeS002G030082P02LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (-22391558382921811442130339643453066247959) (80657857038050236907000972978812646895186) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 356869094943549748676541777220444998905561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (356869094943549748676541777220444998905561 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 356869094943549748676541777220444998905561 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396284030740825950475547804569656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356869094943549748676541777220444998905561 : Int) * 1 * (396284030740825950475547804569656100000000 : Int) = (356869094943549748676541777220444998905561 : Int) * 99071007685206487618886951142414025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082P02LogArgument / pow2z (2 : Int)) = N3.frac (356869094943549748676541777220444998905561) (396284030740825950475547804569656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (396284030740825950475547804569656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396284030740825950475547804569656099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (356869094943549748676541777220444998905561 : Int) * 3 ≤ (4 : Int) * 396284030740825950475547804569656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514528838132654555872565886617289403283317 rfl
  have hBridge42 : (q11EdgeS002G030082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (396284030740825950475547804569656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396284030740825950475547804569656099999999 rfl
  have hInt45 : (2 : Int) * 396284030740825950475547804569656100000000 ≤ (356869094943549748676541777220444998905561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278039223348997345078529722522022796716683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G030082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G030082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 356869094943549748676541777220444998905561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G030082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G030082P02LogDown_exact : rdn (q11EdgeS002G030082P02LogArgument / pow2z q11EdgeS002G030082P02LogK) = q11EdgeS002G030082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P02LogArgument = N3.frac (356869094943549748676541777220444998905561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396284030740825950475547804569656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356869094943549748676541777220444998905561 : Int) * 1 * (396284030740825950475547804569656100000000 : Int) = (356869094943549748676541777220444998905561 : Int) * 99071007685206487618886951142414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P02LogArgument / pow2z q11EdgeS002G030082P02LogK) = N3.frac (356869094943549748676541777220444998905561) (396284030740825950475547804569656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396284030740825950475547804569656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (990152741584 : Int) * 396284030740825950475547804569656100000000 ≤ (356869094943549748676541777220444998905561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343325579043883929222206822682651208462336 rfl
  have hInt18 : (356869094943549748676541777220444998905561 : Int) * 1099511627776 < ((990152741584 : Int)+1) * 396284030740825950475547804569656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52958451696942021253340981887004891537663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082P02LogArgument / pow2z q11EdgeS002G030082P02LogK)) = N3.frac (990152741584) 1099511627776 := root129_rdn_cert (990152741584 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P02LogDown = N3.frac (61884546349) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990152741584 : Int) * 68719476736 = (61884546349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082P02LogArgument / pow2z q11EdgeS002G030082P02LogK)) = q11EdgeS002G030082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P02LogUp_exact : rup (q11EdgeS002G030082P02LogArgument / pow2z q11EdgeS002G030082P02LogK) = q11EdgeS002G030082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P02LogArgument = N3.frac (356869094943549748676541777220444998905561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396284030740825950475547804569656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356869094943549748676541777220444998905561 : Int) * 1 * (396284030740825950475547804569656100000000 : Int) = (356869094943549748676541777220444998905561 : Int) * 99071007685206487618886951142414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P02LogArgument / pow2z q11EdgeS002G030082P02LogK) = N3.frac (356869094943549748676541777220444998905561) (396284030740825950475547804569656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396284030740825950475547804569656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((990152741585 : Int)-1) * 396284030740825950475547804569656100000000 < (356869094943549748676541777220444998905561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343325579043883929222206822682651208462335 rfl
  have hInt18 : (356869094943549748676541777220444998905561 : Int) * 1099511627776 ≤ (990152741585 : Int) * 396284030740825950475547804569656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52958451696942021253340981887004891537664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082P02LogArgument / pow2z q11EdgeS002G030082P02LogK)) = N3.frac (990152741585) 1099511627776 := root129_rup_cert (990152741585 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P02LogUp = N3.frac (990152741585) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990152741585 : Int) * 1099511627776 = (990152741585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082P02LogArgument / pow2z q11EdgeS002G030082P02LogK)) = q11EdgeS002G030082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P02LogY_exact : logCoordinate q11EdgeS002G030082P02LogDown = q11EdgeS002G030082P02LogY := by
  have hBridge1 : q11EdgeS002G030082P02LogDown = N3.frac (61884546349) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((61884546349 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-6834930387 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082P02LogDown - (1 : Rat)) = N3.frac (-6834930387) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((61884546349 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (130604023085 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082P02LogDown + (1 : Rat)) = N3.frac (130604023085) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6834930387 : Int) * 68719476736 * (130604023085 : Int) = (-6834930387 : Int) * 68719476736 * (130604023085 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082P02LogDown - (1 : Rat)) / (q11EdgeS002G030082P02LogDown + (1 : Rat))) = N3.frac (-6834930387) (130604023085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082P02LogDown = ((q11EdgeS002G030082P02LogDown - (1 : Rat)) / (q11EdgeS002G030082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082P02LogDown = N3.frac (-6834930387) (130604023085) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt23 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6834930387 : Int) * 130604023085 = (-6834930387 : Int) * 130604023085 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082P02LogDown = q11EdgeS002G030082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082P02LogH0 : Rat := ((111289252088902115376617681507537708322685805427928430171138398911776156685053509041461311043617309193923411327868 : Rat) / 111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125)
def q11EdgeS002G030082P02LogH1 : Rat := ((6529164869033434869130168063785512501146748026964079957213492606955773222824141906218707341 : Rat) / 19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375)
def q11EdgeS002G030082P02LogH2 : Rat := ((76579164737771620734370140433830380251660978851176020999907143518688 : Rat) / 382146648650262493950175428083940472583472084086355181603463893953125)
def q11EdgeS002G030082P02LogH3 : Rat := ((3207340757936452755299958845196928320542274727 : Rat) / 22403555387197769913372104934472313892030948125)
def q11EdgeS002G030082P02LogH4 : Rat := ((188051965766415565817396 : Rat) / 1688683673752734078805275)
def q11EdgeS002G030082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P02LogP1 : Rat := ((46716273395135969769 : Rat) / 17057410845987212917225)
def q11EdgeS002G030082P02LogP2 : Rat := ((2182410199929088827829136479288081913361 : Rat) / 290955264768802206667170193954185894701700625)
def q11EdgeS002G030082P02LogP3 : Rat := ((101954071560220665104853626137490198088285453112807773183609 : Rat) / 4962943488964447973378901663427798345239897195926690670174855765625)
def q11EdgeS002G030082P02LogP4 : Rat := ((4762914280754525469125731013519443261349776478893210122792436380643734710316321 : Rat) / 84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625)
def q11EdgeS002G030082P02LogP5 : Rat := ((222505605697325811053689275630546394823270969287369986841589721952361546030611703446438787083299849 : Rat) / 1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625)
def q11EdgeS002G030082P02LogP6 : Rat := ((10394632707706596245382131698182824171200802032043327575327667798876939144337570205708763256761939170398573819226264881 : Rat) / 24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625)
theorem q11EdgeS002G030082P02LogH6_exact : hsum (q11EdgeS002G030082P02LogY ^ 2) 6 0 = q11EdgeS002G030082P02LogH6 := by
  have hBridge1 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt2 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge6 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge8 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082P02LogH5_exact : hsum (q11EdgeS002G030082P02LogY ^ 2) 5 1 = q11EdgeS002G030082P02LogH5 := by
  have hBridge1 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt2 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge6 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge8 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46716273395135969769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17057410845987212917225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH6)) = q11EdgeS002G030082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 5 0 q11EdgeS002G030082P02LogH6 q11EdgeS002G030082P02LogH5 q11EdgeS002G030082P02LogH6_exact hBridge32
theorem q11EdgeS002G030082P02LogH4_exact : hsum (q11EdgeS002G030082P02LogY ^ 2) 4 2 = q11EdgeS002G030082P02LogH4 := by
  have hBridge1 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt2 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge6 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge8 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P02LogH4 = N3.frac (188051965766415565817396) (1688683673752734078805275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (187631519305859342089475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46716273395135969769 : Int) * (1 : Int) * (187631519305859342089475 : Int) = (46716273395135969769 : Int) * 17057410845987212917225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH5) = N3.frac (46716273395135969769) (187631519305859342089475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187631519305859342089475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1688683673752734078805275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 187631519305859342089475 + (46716273395135969769 : Int) * 9) * (1688683673752734078805275 : Int) = (188051965766415565817396 : Int) * 9 * 187631519305859342089475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH5)) = N3.frac (188051965766415565817396) (1688683673752734078805275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1688683673752734078805275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1688683673752734078805275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188051965766415565817396 : Int) * 1688683673752734078805275 = (188051965766415565817396 : Int) * 1688683673752734078805275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH5)) = q11EdgeS002G030082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 4 1 q11EdgeS002G030082P02LogH5 q11EdgeS002G030082P02LogH4 q11EdgeS002G030082P02LogH5_exact hBridge32
theorem q11EdgeS002G030082P02LogH3_exact : hsum (q11EdgeS002G030082P02LogY ^ 2) 3 3 = q11EdgeS002G030082P02LogH3 := by
  have hBridge1 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt2 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge6 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge8 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P02LogH3 = N3.frac (3207340757936452755299958845196928320542274727) (22403555387197769913372104934472313892030948125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P02LogH4 = N3.frac (188051965766415565817396) (1688683673752734078805275) := rfl
  have hInt19 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1688683673752734078805275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3200507912456824273338872133496044841718706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46716273395135969769 : Int) * (188051965766415565817396 : Int) * (3200507912456824273338872133496044841718706875 : Int) = (976120782804068851583815957269068403366836 : Int) * 17057410845987212917225 * 1688683673752734078805275 := rfl
  have hBridge23 : ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH4) = N3.frac (976120782804068851583815957269068403366836) (3200507912456824273338872133496044841718706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3200507912456824273338872133496044841718706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22403555387197769913372104934472313892030948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3200507912456824273338872133496044841718706875 + (976120782804068851583815957269068403366836 : Int) * 7) * (22403555387197769913372104934472313892030948125 : Int) = (3207340757936452755299958845196928320542274727 : Int) * 7 * 3200507912456824273338872133496044841718706875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH4)) = N3.frac (3207340757936452755299958845196928320542274727) (22403555387197769913372104934472313892030948125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22403555387197769913372104934472313892030948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22403555387197769913372104934472313892030948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3207340757936452755299958845196928320542274727 : Int) * 22403555387197769913372104934472313892030948125 = (3207340757936452755299958845196928320542274727 : Int) * 22403555387197769913372104934472313892030948125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH4)) = q11EdgeS002G030082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 3 2 q11EdgeS002G030082P02LogH4 q11EdgeS002G030082P02LogH3 q11EdgeS002G030082P02LogH4_exact hBridge32
theorem q11EdgeS002G030082P02LogH2_exact : hsum (q11EdgeS002G030082P02LogY ^ 2) 2 4 = q11EdgeS002G030082P02LogH2 := by
  have hBridge1 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt2 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge6 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge8 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P02LogH2 = N3.frac (76579164737771620734370140433830380251660978851176020999907143518688) (382146648650262493950175428083940472583472084086355181603463893953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P02LogH3 = N3.frac (3207340757936452755299958845196928320542274727) (22403555387197769913372104934472313892030948125) := rfl
  have hInt19 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22403555387197769913372104934472313892030948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382146648650262493950175428083940472583472084086355181603463893953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46716273395135969769 : Int) * (3207340757936452755299958845196928320542274727 : Int) * (382146648650262493950175428083940472583472084086355181603463893953125 : Int) = (149835007719121944335054817042285734966562033904984679214364728063 : Int) * 17057410845987212917225 * 22403555387197769913372104934472313892030948125 := rfl
  have hBridge23 : ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH3) = N3.frac (149835007719121944335054817042285734966562033904984679214364728063) (382146648650262493950175428083940472583472084086355181603463893953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382146648650262493950175428083940472583472084086355181603463893953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382146648650262493950175428083940472583472084086355181603463893953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 382146648650262493950175428083940472583472084086355181603463893953125 + (149835007719121944335054817042285734966562033904984679214364728063 : Int) * 5) * (382146648650262493950175428083940472583472084086355181603463893953125 : Int) = (76579164737771620734370140433830380251660978851176020999907143518688 : Int) * 5 * 382146648650262493950175428083940472583472084086355181603463893953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH3)) = N3.frac (76579164737771620734370140433830380251660978851176020999907143518688) (382146648650262493950175428083940472583472084086355181603463893953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382146648650262493950175428083940472583472084086355181603463893953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382146648650262493950175428083940472583472084086355181603463893953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76579164737771620734370140433830380251660978851176020999907143518688 : Int) * 382146648650262493950175428083940472583472084086355181603463893953125 = (76579164737771620734370140433830380251660978851176020999907143518688 : Int) * 382146648650262493950175428083940472583472084086355181603463893953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH3)) = q11EdgeS002G030082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 2 3 q11EdgeS002G030082P02LogH3 q11EdgeS002G030082P02LogH2 q11EdgeS002G030082P02LogH3_exact hBridge32
theorem q11EdgeS002G030082P02LogH1_exact : hsum (q11EdgeS002G030082P02LogY ^ 2) 1 5 = q11EdgeS002G030082P02LogH1 := by
  have hBridge1 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt2 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge6 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge8 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P02LogH1 = N3.frac (6529164869033434869130168063785512501146748026964079957213492606955773222824141906218707341) (19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P02LogH2 = N3.frac (76579164737771620734370140433830380251660978851176020999907143518688) (382146648650262493950175428083940472583472084086355181603463893953125) := rfl
  have hInt19 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382146648650262493950175428083940472583472084086355181603463893953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6518432389444652184224251982066080385539001960961721399655110711930214540555047568655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46716273395135969769 : Int) * (76579164737771620734370140433830380251660978851176020999907143518688 : Int) * (6518432389444652184224251982066080385539001960961721399655110711930214540555047568655078125 : Int) = (3577493196260894968638693906477371869248688667452852519460631675186227423031445854543072 : Int) * 17057410845987212917225 * 382146648650262493950175428083940472583472084086355181603463893953125 := rfl
  have hBridge23 : ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH2) = N3.frac (3577493196260894968638693906477371869248688667452852519460631675186227423031445854543072) (6518432389444652184224251982066080385539001960961721399655110711930214540555047568655078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6518432389444652184224251982066080385539001960961721399655110711930214540555047568655078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6518432389444652184224251982066080385539001960961721399655110711930214540555047568655078125 + (3577493196260894968638693906477371869248688667452852519460631675186227423031445854543072 : Int) * 3) * (19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375 : Int) = (6529164869033434869130168063785512501146748026964079957213492606955773222824141906218707341 : Int) * 3 * 6518432389444652184224251982066080385539001960961721399655110711930214540555047568655078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH2)) = N3.frac (6529164869033434869130168063785512501146748026964079957213492606955773222824141906218707341) (19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6529164869033434869130168063785512501146748026964079957213492606955773222824141906218707341 : Int) * 19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375 = (6529164869033434869130168063785512501146748026964079957213492606955773222824141906218707341 : Int) * 19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH2)) = q11EdgeS002G030082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 1 4 q11EdgeS002G030082P02LogH2 q11EdgeS002G030082P02LogH1 q11EdgeS002G030082P02LogH2_exact hBridge32
theorem q11EdgeS002G030082P02LogH0_exact : hsum (q11EdgeS002G030082P02LogY ^ 2) 0 6 = q11EdgeS002G030082P02LogH0 := by
  have hBridge1 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt2 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge6 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge8 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P02LogH0 = N3.frac (111289252088902115376617681507537708322685805427928430171138398911776156685053509041461311043617309193923411327868) (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P02LogH1 = N3.frac (6529164869033434869130168063785512501146748026964079957213492606955773222824141906218707341) (19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375) := rfl
  have hInt19 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46716273395135969769 : Int) * (6529164869033434869130168063785512501146748026964079957213492606955773222824141906218707341 : Int) * (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 : Int) = (101672750354561027260405456167511324942108608414386108896717644910812343008174617191837788969420423331878124743 : Int) * 17057410845987212917225 * 19555297168333956552672755946198241156617005882885164198965332135790643621665142705965234375 := rfl
  have hBridge23 : ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH1) = N3.frac (101672750354561027260405456167511324942108608414386108896717644910812343008174617191837788969420423331878124743) (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 + (101672750354561027260405456167511324942108608414386108896717644910812343008174617191837788969420423331878124743 : Int) * 1) * (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 : Int) = (111289252088902115376617681507537708322685805427928430171138398911776156685053509041461311043617309193923411327868 : Int) * 1 * 111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH1)) = N3.frac (111289252088902115376617681507537708322685805427928430171138398911776156685053509041461311043617309193923411327868) (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111289252088902115376617681507537708322685805427928430171138398911776156685053509041461311043617309193923411327868 : Int) * 111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 = (111289252088902115376617681507537708322685805427928430171138398911776156685053509041461311043617309193923411327868 : Int) * 111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P02LogY ^ 2) * q11EdgeS002G030082P02LogH1)) = q11EdgeS002G030082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 0 5 q11EdgeS002G030082P02LogH1 q11EdgeS002G030082P02LogH0 q11EdgeS002G030082P02LogH1_exact hBridge32
theorem q11EdgeS002G030082P02LogP0_exact : (q11EdgeS002G030082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P02LogP0 := by
  have hBridge1 : q11EdgeS002G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082P02LogP1_exact : (q11EdgeS002G030082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P02LogP1 := by
  have hBridge1 : q11EdgeS002G030082P02LogP1 = N3.frac (46716273395135969769) (17057410845987212917225) := rfl
  have hBridge2 : q11EdgeS002G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt4 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge8 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge10 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46716273395135969769 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 1 * 17057410845987212917225 := rfl
  have hBridge15 : (q11EdgeS002G030082P02LogP0 * (q11EdgeS002G030082P02LogY ^ 2)) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46716273395135969769 : Int) * 17057410845987212917225 = (46716273395135969769 : Int) * 17057410845987212917225 := rfl
  have hBridge19 : (q11EdgeS002G030082P02LogP0 * (q11EdgeS002G030082P02LogY ^ 2)) = q11EdgeS002G030082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 0 q11EdgeS002G030082P02LogP0 q11EdgeS002G030082P02LogP1 q11EdgeS002G030082P02LogP0_exact hBridge19
theorem q11EdgeS002G030082P02LogP2_exact : (q11EdgeS002G030082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P02LogP2 := by
  have hBridge1 : q11EdgeS002G030082P02LogP2 = N3.frac (2182410199929088827829136479288081913361) (290955264768802206667170193954185894701700625) := rfl
  have hBridge2 : q11EdgeS002G030082P02LogP1 = N3.frac (46716273395135969769) (17057410845987212917225) := rfl
  have hBridge3 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt4 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge8 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge10 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge9.trans hBridge8
  have hInt11 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (290955264768802206667170193954185894701700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46716273395135969769 : Int) * (46716273395135969769 : Int) * (290955264768802206667170193954185894701700625 : Int) = (2182410199929088827829136479288081913361 : Int) * 17057410845987212917225 * 17057410845987212917225 := rfl
  have hBridge15 : (q11EdgeS002G030082P02LogP1 * (q11EdgeS002G030082P02LogY ^ 2)) = N3.frac (2182410199929088827829136479288081913361) (290955264768802206667170193954185894701700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (290955264768802206667170193954185894701700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (290955264768802206667170193954185894701700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2182410199929088827829136479288081913361 : Int) * 290955264768802206667170193954185894701700625 = (2182410199929088827829136479288081913361 : Int) * 290955264768802206667170193954185894701700625 := rfl
  have hBridge19 : (q11EdgeS002G030082P02LogP1 * (q11EdgeS002G030082P02LogY ^ 2)) = q11EdgeS002G030082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 1 q11EdgeS002G030082P02LogP1 q11EdgeS002G030082P02LogP2 q11EdgeS002G030082P02LogP1_exact hBridge19
theorem q11EdgeS002G030082P02LogP3_exact : (q11EdgeS002G030082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P02LogP3 := by
  have hBridge1 : q11EdgeS002G030082P02LogP3 = N3.frac (101954071560220665104853626137490198088285453112807773183609) (4962943488964447973378901663427798345239897195926690670174855765625) := rfl
  have hBridge2 : q11EdgeS002G030082P02LogP2 = N3.frac (2182410199929088827829136479288081913361) (290955264768802206667170193954185894701700625) := rfl
  have hBridge3 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt4 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge8 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge10 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge9.trans hBridge8
  have hInt11 : (290955264768802206667170193954185894701700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4962943488964447973378901663427798345239897195926690670174855765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2182410199929088827829136479288081913361 : Int) * (46716273395135969769 : Int) * (4962943488964447973378901663427798345239897195926690670174855765625 : Int) = (101954071560220665104853626137490198088285453112807773183609 : Int) * 290955264768802206667170193954185894701700625 * 17057410845987212917225 := rfl
  have hBridge15 : (q11EdgeS002G030082P02LogP2 * (q11EdgeS002G030082P02LogY ^ 2)) = N3.frac (101954071560220665104853626137490198088285453112807773183609) (4962943488964447973378901663427798345239897195926690670174855765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4962943488964447973378901663427798345239897195926690670174855765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4962943488964447973378901663427798345239897195926690670174855765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101954071560220665104853626137490198088285453112807773183609 : Int) * 4962943488964447973378901663427798345239897195926690670174855765625 = (101954071560220665104853626137490198088285453112807773183609 : Int) * 4962943488964447973378901663427798345239897195926690670174855765625 := rfl
  have hBridge19 : (q11EdgeS002G030082P02LogP2 * (q11EdgeS002G030082P02LogY ^ 2)) = q11EdgeS002G030082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 2 q11EdgeS002G030082P02LogP2 q11EdgeS002G030082P02LogP3 q11EdgeS002G030082P02LogP2_exact hBridge19
theorem q11EdgeS002G030082P02LogP4_exact : (q11EdgeS002G030082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P02LogP4 := by
  have hBridge1 : q11EdgeS002G030082P02LogP4 = N3.frac (4762914280754525469125731013519443261349776478893210122792436380643734710316321) (84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625) := rfl
  have hBridge2 : q11EdgeS002G030082P02LogP3 = N3.frac (101954071560220665104853626137490198088285453112807773183609) (4962943488964447973378901663427798345239897195926690670174855765625) := rfl
  have hBridge3 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt4 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge8 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge10 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge9.trans hBridge8
  have hInt11 : (4962943488964447973378901663427798345239897195926690670174855765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101954071560220665104853626137490198088285453112807773183609 : Int) * (46716273395135969769 : Int) * (84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625 : Int) = (4762914280754525469125731013519443261349776478893210122792436380643734710316321 : Int) * 4962943488964447973378901663427798345239897195926690670174855765625 * 17057410845987212917225 := rfl
  have hBridge15 : (q11EdgeS002G030082P02LogP3 * (q11EdgeS002G030082P02LogY ^ 2)) = N3.frac (4762914280754525469125731013519443261349776478893210122792436380643734710316321) (84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4762914280754525469125731013519443261349776478893210122792436380643734710316321 : Int) * 84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625 = (4762914280754525469125731013519443261349776478893210122792436380643734710316321 : Int) * 84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625 := rfl
  have hBridge19 : (q11EdgeS002G030082P02LogP3 * (q11EdgeS002G030082P02LogY ^ 2)) = q11EdgeS002G030082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 3 q11EdgeS002G030082P02LogP3 q11EdgeS002G030082P02LogP4 q11EdgeS002G030082P02LogP3_exact hBridge19
theorem q11EdgeS002G030082P02LogP5_exact : (q11EdgeS002G030082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P02LogP5 := by
  have hBridge1 : q11EdgeS002G030082P02LogP5 = N3.frac (222505605697325811053689275630546394823270969287369986841589721952361546030611703446438787083299849) (1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625) := rfl
  have hBridge2 : q11EdgeS002G030082P02LogP4 = N3.frac (4762914280754525469125731013519443261349776478893210122792436380643734710316321) (84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625) := rfl
  have hBridge3 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt4 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge8 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge10 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge9.trans hBridge8
  have hInt11 : (84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4762914280754525469125731013519443261349776478893210122792436380643734710316321 : Int) * (46716273395135969769 : Int) * (1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625 : Int) = (222505605697325811053689275630546394823270969287369986841589721952361546030611703446438787083299849 : Int) * 84654966096683794600314960806052992019987038454048329865650788466626162864351267125390625 * 17057410845987212917225 := rfl
  have hBridge15 : (q11EdgeS002G030082P02LogP4 * (q11EdgeS002G030082P02LogY ^ 2)) = N3.frac (222505605697325811053689275630546394823270969287369986841589721952361546030611703446438787083299849) (1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222505605697325811053689275630546394823270969287369986841589721952361546030611703446438787083299849 : Int) * 1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625 = (222505605697325811053689275630546394823270969287369986841589721952361546030611703446438787083299849 : Int) * 1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625 := rfl
  have hBridge19 : (q11EdgeS002G030082P02LogP4 * (q11EdgeS002G030082P02LogY ^ 2)) = q11EdgeS002G030082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 4 q11EdgeS002G030082P02LogP4 q11EdgeS002G030082P02LogP5 q11EdgeS002G030082P02LogP4_exact hBridge19
theorem q11EdgeS002G030082P02LogP6_exact : (q11EdgeS002G030082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P02LogP6 := by
  have hBridge1 : q11EdgeS002G030082P02LogP6 = N3.frac (10394632707706596245382131698182824171200802032043327575327667798876939144337570205708763256761939170398573819226264881) (24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625) := rfl
  have hBridge2 : q11EdgeS002G030082P02LogP5 = N3.frac (222505605697325811053689275630546394823270969287369986841589721952361546030611703446438787083299849) (1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625) := rfl
  have hBridge3 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hInt4 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge8 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge10 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge9.trans hBridge8
  have hInt11 : (1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222505605697325811053689275630546394823270969287369986841589721952361546030611703446438787083299849 : Int) * (46716273395135969769 : Int) * (24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625 : Int) = (10394632707706596245382131698182824171200802032043327575327667798876939144337570205708763256761939170398573819226264881 : Int) * 1443994536864253952589055533134677883087580478175507065743398458011238238208380966548954198112310243773916015625 * 17057410845987212917225 := rfl
  have hBridge15 : (q11EdgeS002G030082P02LogP5 * (q11EdgeS002G030082P02LogY ^ 2)) = N3.frac (10394632707706596245382131698182824171200802032043327575327667798876939144337570205708763256761939170398573819226264881) (24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10394632707706596245382131698182824171200802032043327575327667798876939144337570205708763256761939170398573819226264881 : Int) * 24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625 = (10394632707706596245382131698182824171200802032043327575327667798876939144337570205708763256761939170398573819226264881 : Int) * 24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625 := rfl
  have hBridge19 : (q11EdgeS002G030082P02LogP5 * (q11EdgeS002G030082P02LogY ^ 2)) = q11EdgeS002G030082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02LogY ^ 2) 5 q11EdgeS002G030082P02LogP5 q11EdgeS002G030082P02LogP6 q11EdgeS002G030082P02LogP5_exact hBridge19
def q11EdgeS002G030082P02LogPositive : QI := ⟨((704529772865 : Rat) / 549755813888), ((352264886433 : Rat) / 274877906944)⟩
theorem q11EdgeS002G030082P02LogPositive_exact : logPos q11EdgeS002G030082P02LogArgument q11EdgeS002G030082P02LogK = q11EdgeS002G030082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082P02LogArgument q11EdgeS002G030082P02LogK q11EdgeS002G030082P02LogDown q11EdgeS002G030082P02LogUp q11EdgeS002G030082P02LogY q11EdgeS002G030082P02LogH0 q11EdgeS002G030082P02LogP6 q11EdgeS002G030082P02LogPositive
    q11EdgeS002G030082P02LogDown_exact q11EdgeS002G030082P02LogUp_exact q11EdgeS002G030082P02LogY_exact q11EdgeS002G030082P02LogH0_exact q11EdgeS002G030082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P02LogDown = N3.frac (61884546349) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G030082P02LogUp = N3.frac (990152741585) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082P02LogY = N3.frac (-6834930387) (130604023085) := rfl
  have hBridge7 : q11EdgeS002G030082P02LogH0 = N3.frac (111289252088902115376617681507537708322685805427928430171138398911776156685053509041461311043617309193923411327868) (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125) := rfl
  have hBridge8 : q11EdgeS002G030082P02LogP6 = N3.frac (10394632707706596245382131698182824171200802032043327575327667798876939144337570205708763256761939170398573819226264881) (24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (61884546349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61884546348 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (130604023085 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130604023084 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6834930387 : Int) * 1 < (0 : Int) * 130604023085 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6834930386 rfl
  have hBridge16 : q11EdgeS002G030082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082P02LogY) = N3.frac (6834930387) (130604023085) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6834930387) (130604023085))
  have hInt18 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6834930387 : Int) * (111289252088902115376617681507537708322685805427928430171138398911776156685053509041461311043617309193923411327868 : Int) * (14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 : Int) = (-760654290848940293856224140617357452163068012972917565837921453104626585468745417668463157736878629008721599835545013124916 : Int) * 130604023085 * 111187579338547554349357276051370196997743696819514044062241681266865344342045334424269473254647888770591533203125 := rfl
  have hBridge22 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0) = N3.frac (-760654290848940293856224140617357452163068012972917565837921453104626585468745417668463157736878629008721599835545013124916) (14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-760654290848940293856224140617357452163068012972917565837921453104626585468745417668463157736878629008721599835545013124916 : Int) * (14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 : Int) = (-1521308581697880587712448281234714904326136025945835131675842906209253170937490835336926315473757258017443199671090026249832 : Int) * 1 * 14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) = N3.frac (-1521308581697880587712448281234714904326136025945835131675842906209253170937490835336926315473757258017443199671090026249832) (14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3216882626384394790446045107577900304549363322574542918137037566154939832317764844996135472155029402486592151414754559067832420538151534423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6834930387 : Int) * (10394632707706596245382131698182824171200802032043327575327667798876939144337570205708763256761939170398573819226264881 : Int) * (3216882626384394790446045107577900304549363322574542918137037566154939832317764844996135472155029402486592151414754559067832420538151534423828125 : Int) = (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947 : Int) * 130604023085 * 24630808074654607722921394627557389723033150335014757850612175620753312511313172041679878793720157494845153156981362976272304931640625 := rfl
  have hBridge32 : ((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) = N3.frac (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947) (3216882626384394790446045107577900304549363322574542918137037566154939832317764844996135472155029402486592151414754559067832420538151534423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (130604023085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6834930387 : Int) * (-6834930387 : Int) * (17057410845987212917225 : Int) = (46716273395135969769 : Int) * 130604023085 * 130604023085 := rfl
  have hBridge37 : (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) = N3.frac (46716273395135969769) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082P02LogY ^ 2) = (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogY) := pow_two q11EdgeS002G030082P02LogY
  have hBridge39 : (q11EdgeS002G030082P02LogY ^ 2) = N3.frac (46716273395135969769) (17057410845987212917225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 17057410845987212917225 - (46716273395135969769 : Int) * 1) * (17057410845987212917225 : Int) = (17010694572592076947456 : Int) * 1 * 17057410845987212917225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2)) = N3.frac (17010694572592076947456) (17057410845987212917225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3216882626384394790446045107577900304549363322574542918137037566154939832317764844996135472155029402486592151414754559067832420538151534423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17057410845987212917225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3208072334505332133546537941823715095658204556023645217966553455729334834905229576806070317588301239603192451227506637126188104522137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17010694572592076947456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947 : Int) * 17057410845987212917225 * (3208072334505332133546537941823715095658204556023645217966553455729334834905229576806070317588301239603192451227506637126188104522137600000000000 : Int) = (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947 : Int) * 3216882626384394790446045107577900304549363322574542918137037566154939832317764844996135472155029402486592151414754559067832420538151534423828125 * (17010694572592076947456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))) = N3.frac (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947) (3208072334505332133546537941823715095658204556023645217966553455729334834905229576806070317588301239603192451227506637126188104522137600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3208072334505332133546537941823715095658204556023645217966553455729334834905229576806070317588301239603192451227506637126188104522137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1604036167252666066773268970911857547829102278011822608983276727864667417452614788403035158794150619801596225613753318563094052261068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947 : Int) * (1604036167252666066773268970911857547829102278011822608983276727864667417452614788403035158794150619801596225613753318563094052261068800000000000 : Int) = (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947 : Int) * 1 * 3208072334505332133546537941823715095658204556023645217966553455729334834905229576806070317588301239603192451227506637126188104522137600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2)))) = N3.frac (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947) (1604036167252666066773268970911857547829102278011822608983276727864667417452614788403035158794150619801596225613753318563094052261068800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G030082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G030082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G030082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G030082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((990152741585 : Int) * 68719476736 - (61884546349 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G030082P02LogUp - q11EdgeS002G030082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (990152741584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (61884546349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (990152741584 : Int) = (1 : Int) * 1099511627776 * (61884546349 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082P02LogUp - q11EdgeS002G030082P02LogDown) / q11EdgeS002G030082P02LogDown) = N3.frac (1) (990152741584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1604036167252666066773268970911857547829102278011822608983276727864667417452614788403035158794150619801596225613753318563094052261068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24702156975691057428308342152042606236568175081382068178342461609115878228770267741406741445429919544944581874451801105871648404820459520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1521308581697880587712448281234714904326136025945835131675842906209253170937490835336926315473757258017443199671090026249832 : Int) * 1604036167252666066773268970911857547829102278011822608983276727864667417452614788403035158794150619801596225613753318563094052261068800000000000 - (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947 : Int) * 14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625) * (24702156975691057428308342152042606236568175081382068178342461609115878228770267741406741445429919544944581874451801105871648404820459520000000000 : Int) = (-2587851563392589853966961896604485863820964231633974636696822855611797605376898036914671441549385311822491977177964981054307637207144164510002523 : Int) * 14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 * 1604036167252666066773268970911857547829102278011822608983276727864667417452614788403035158794150619801596225613753318563094052261068800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))))) = N3.frac (-2587851563392589853966961896604485863820964231633974636696822855611797605376898036914671441549385311822491977177964981054307637207144164510002523) (24702156975691057428308342152042606236568175081382068178342461609115878228770267741406741445429919544944581874451801105871648404820459520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24702156975691057428308342152042606236568175081382068178342461609115878228770267741406741445429919544944581874451801105871648404820459520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2587851563392589853966961896604485863820964231633974636696822855611797605376898036914671441549385311822491977177964981054307637207144164510002523 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 24702156975691057428308342152042606236568175081382068178342461609115878228770267741406741445429919544944581874451801105871648404820459520000000000) * (1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 : Int) = (1545732878882143262860071551167505054885250207743312933417667405559413446163368269234392365916612455645014483803692112083619563733346756041228419800637041 : Int) * 24702156975691057428308342152042606236568175081382068178342461609115878228770267741406741445429919544944581874451801105871648404820459520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))))) + ((q11EdgeS002G030082P02LogK : Rat) * L2.lo)) = N3.frac (1545732878882143262860071551167505054885250207743312933417667405559413446163368269234392365916612455645014483803692112083619563733346756041228419800637041) (1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1604036167252666066773268970911857547829102278011822608983276727864667417452614788403035158794150619801596225613753318563094052261068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1521308581697880587712448281234714904326136025945835131675842906209253170937490835336926315473757258017443199671090026249832 : Int) * 1604036167252666066773268970911857547829102278011822608983276727864667417452614788403035158794150619801596225613753318563094052261068800000000000 + (71046590955607903757902440370745697609218452087584287345202108120385395831182637584744666855831261260802783098492242663657838947 : Int) * 14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625) * (123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000 : Int) = (-12939257816962938328659802319405250602129004063332441363842492790078736865759839645222399205620738508433764087875590741642941018230350619242814777 : Int) * 14521545178696933818613749836325870854574315472329053289186719717026893478034962993263835469210822948540848871566481494140625 * 1604036167252666066773268970911857547829102278011822608983276727864667417452614788403035158794150619801596225613753318563094052261068800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))))) = N3.frac (-12939257816962938328659802319405250602129004063332441363842492790078736865759839645222399205620738508433764087875590741642941018230350619242814777) (123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990152741584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12939257816962938328659802319405250602129004063332441363842492790078736865759839645222399205620738508433764087875590741642941018230350619242814777 : Int) * 990152741584 + (1 : Int) * 123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000) * (123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000 : Int) = (-12939257816838199205400022706112405698923114127094208849932012636423340482515541881541127484819461625154193488889132267996027933616104219242814777 : Int) * 123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000 * 990152741584 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))))) + ((q11EdgeS002G030082P02LogUp - q11EdgeS002G030082P02LogDown) / q11EdgeS002G030082P02LogDown)) = N3.frac (-12939257816838199205400022706112405698923114127094208849932012636423340482515541881541127484819461625154193488889132267996027933616104219242814777) (123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12939257816838199205400022706112405698923114127094208849932012636423340482515541881541127484819461625154193488889132267996027933616104219242814777 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000) * (1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 : Int) = (1545732878883361525210479835802924334128070427006946628690302009001302784309387536022706706787854326849822431181182266700074212865809008134645551851889039 : Int) * 123510784878455287141541710760213031182840875406910340891712308045579391143851338707033707227149597724722909372259005529358242024102297600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))))) + ((q11EdgeS002G030082P02LogUp - q11EdgeS002G030082P02LogDown) / q11EdgeS002G030082P02LogDown)) + ((q11EdgeS002G030082P02LogK : Rat) * L2.hi)) = N3.frac (1545732878883361525210479835802924334128070427006946628690302009001302784309387536022706706787854326849822431181182266700074212865809008134645551851889039) (1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1409059545730 : Int) * 1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 ≤ (1545732878882143262860071551167505054885250207743312933417667405559413446163368269234392365916612455645014483803692112083619563733346756041228419800637041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1041508232519730059223433120698187827089293472540457911325045111832096311029561167128808261491784967429509665527506201517755166424701621630702351670050816 rfl
  have hInt115 : (1545732878882143262860071551167505054885250207743312933417667405559413446163368269234392365916612455645014483803692112083619563733346756041228419800637041 : Int) * 1099511627776 < ((1409059545730 : Int)+1) * 1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164651776058934854268185148444517555555636951355150886445582896425514930609612062432067785648347822850987496310960649354883915841922378369297648329949183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))))) + ((q11EdgeS002G030082P02LogK : Rat) * L2.lo))) = N3.frac (1409059545730) 1099511627776 := root129_rdn_cert (1409059545730 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1409059545732 : Int)-1) * 1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 < (1545732878883361525210479835802924334128070427006946628690302009001302784309387536022706706787854326849822431181182266700074212865809008134645551851889039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1174841843896693883417597276081430487927479418461278052010415513363419070467904484071608049358180675634562747441011572361633126266012097468328531422347263 rfl
  have hInt119 : (1545732878883361525210479835802924334128070427006946628690302009001302784309387536022706706787854326849822431181182266700074212865809008134645551851889039 : Int) * 1099511627776 ≤ (1409059545732 : Int) * 1206160008578664913491618269142705382644930423895608797770628008257611241639173229560876047140132790280497161838466850872639082266624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31318164681971030074020993061274894717451005434330745760212494894192171171268745489267997781952114645934414397455278511005956000611902531671468577652736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))))) + ((q11EdgeS002G030082P02LogUp - q11EdgeS002G030082P02LogDown) / q11EdgeS002G030082P02LogDown)) + ((q11EdgeS002G030082P02LogK : Rat) * L2.hi))) = N3.frac (1409059545732) 1099511627776 := root129_rup_cert (1409059545732 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082P02LogPositive.lo = N3.frac (704529772865) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G030082P02LogPositive.hi = N3.frac (352264886433) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1409059545730 : Int) * 549755813888 = (704529772865 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))))) + ((q11EdgeS002G030082P02LogK : Rat) * L2.lo))) = q11EdgeS002G030082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1409059545732 : Int) * 274877906944 = (352264886433 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082P02LogY * q11EdgeS002G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P02LogY) * q11EdgeS002G030082P02LogP6) / ((1 : Rat) - (q11EdgeS002G030082P02LogY ^ 2))))) + ((q11EdgeS002G030082P02LogUp - q11EdgeS002G030082P02LogDown) / q11EdgeS002G030082P02LogDown)) + ((q11EdgeS002G030082P02LogK : Rat) * L2.hi))) = q11EdgeS002G030082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082P02LogValue : QI := ⟨((704529772865 : Rat) / 549755813888), ((352264886433 : Rat) / 274877906944)⟩
theorem q11EdgeS002G030082P02LogValue_exact : logI q11EdgeS002G030082P02LogArgument = q11EdgeS002G030082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082P02LogArgument q11EdgeS002G030082P02LogK q11EdgeS002G030082P02LogPositive q11EdgeS002G030082P02LogValue q11EdgeS002G030082P02LogK_exact q11EdgeS002G030082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P02LogArgument = N3.frac (356869094943549748676541777220444998905561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (356869094943549748676541777220444998905561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356869094943549748676541777220444998905560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P02LogPositive.lo = N3.frac (704529772865) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G030082P02LogPositive.hi = N3.frac (352264886433) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G030082P02LogValue.lo = N3.frac (704529772865) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G030082P02LogValue.hi = N3.frac (352264886433) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (704529772865 : Int) * 549755813888 = (704529772865 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G030082P02LogPositive.lo = q11EdgeS002G030082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (352264886433 : Int) * 274877906944 = (352264886433 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G030082P02LogPositive.hi = q11EdgeS002G030082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082P02AtanMagnitude : Rat := ((594283491556876164581 : Rat) / 60796600287500000000)
def q11EdgeS002G030082P02AtanReduced : Rat := ((60796600287500000000 : Rat) / 594283491556876164581)
def q11EdgeS002G030082P02AtanRatio : Rat := ((60796600287500000000 : Rat) / 594283491556876164581)
def q11EdgeS002G030082P02AtanDown : Rat := ((112482628063 : Rat) / 1099511627776)
def q11EdgeS002G030082P02AtanUp : Rat := ((3515082127 : Rat) / 34359738368)
def q11EdgeS002G030082P02AtanIndex : Nat := 0
theorem q11EdgeS002G030082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082P02AtanArgument = q11EdgeS002G030082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082P02AtanArgument = N3.frac (594283491556876164581) (60796600287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (0 : Int) * 60796600287500000000 ≤ (594283491556876164581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594283491556876164581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082P02AtanMagnitude = N3.frac (594283491556876164581) (60796600287500000000) := rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (594283491556876164581 : Int) * 60796600287500000000 = (594283491556876164581 : Int) * 60796600287500000000 := rfl
  have hBridge11 : q11EdgeS002G030082P02AtanArgument = q11EdgeS002G030082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082P02AtanMagnitude = q11EdgeS002G030082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G030082P02AtanMagnitude = N3.frac (594283491556876164581) (60796600287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (1 : Int) * 60796600287500000000 < (594283491556876164581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533486891269376164580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60796600287500000000 * (594283491556876164581 : Int) = (60796600287500000000 : Int) * 1 * (594283491556876164581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082P02AtanMagnitude) = N3.frac (60796600287500000000) (594283491556876164581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082P02AtanReduced = N3.frac (60796600287500000000) (594283491556876164581) := rfl
  have hInt14 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60796600287500000000 : Int) * 594283491556876164581 = (60796600287500000000 : Int) * 594283491556876164581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082P02AtanMagnitude) = q11EdgeS002G030082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082P02AtanIndex_exact : atIdx q11EdgeS002G030082P02AtanReduced = q11EdgeS002G030082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G030082P02AtanReduced = N3.frac (60796600287500000000) (594283491556876164581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (594283491556876164581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594283491556876164580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60796600287500000000 : Int) * 8 < (1 : Int) * 594283491556876164581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107910689256876164580 rfl
  have hBridge13 : q11EdgeS002G030082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082P02AtanIndex]
theorem q11EdgeS002G030082P02AtanRatio_exact : (q11EdgeS002G030082P02AtanReduced - (q11EdgeS002G030082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082P02AtanReduced * ((q11EdgeS002G030082P02AtanIndex : Rat) / 4)) = q11EdgeS002G030082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G030082P02AtanReduced = N3.frac (60796600287500000000) (594283491556876164581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60796600287500000000 : Int) * 1 - (0 : Int) * 594283491556876164581) * (594283491556876164581 : Int) = (60796600287500000000 : Int) * 594283491556876164581 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082P02AtanReduced - ((q11EdgeS002G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (60796600287500000000) (594283491556876164581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796600287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 594283491556876164581 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082P02AtanReduced * ((q11EdgeS002G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082P02AtanReduced * ((q11EdgeS002G030082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60796600287500000000 : Int) * 1 * (594283491556876164581 : Int) = (60796600287500000000 : Int) * 594283491556876164581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P02AtanReduced - ((q11EdgeS002G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P02AtanReduced * ((q11EdgeS002G030082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60796600287500000000) (594283491556876164581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082P02AtanRatio = N3.frac (60796600287500000000) (594283491556876164581) := rfl
  have hInt35 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (594283491556876164581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60796600287500000000 : Int) * 594283491556876164581 = (60796600287500000000 : Int) * 594283491556876164581 := rfl
  have hBridge38 : ((q11EdgeS002G030082P02AtanReduced - ((q11EdgeS002G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P02AtanReduced * ((q11EdgeS002G030082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082P02AtanDown_exact : rdn q11EdgeS002G030082P02AtanRatio = q11EdgeS002G030082P02AtanDown := by
  have hBridge1 : q11EdgeS002G030082P02AtanRatio = N3.frac (60796600287500000000) (594283491556876164581) := rfl
  have hInt2 : 0 < (594283491556876164581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112482628063 : Int) * 594283491556876164581 ≤ (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582852154885402763397 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 < ((112482628063 : Int)+1) * 594283491556876164581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11431336671473401183 rfl
  have hBridge5 : (rdn q11EdgeS002G030082P02AtanRatio) = N3.frac (112482628063) 1099511627776 := root129_rdn_cert (112482628063 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112482628063 : Int) * 1099511627776 = (112482628063 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082P02AtanRatio) = q11EdgeS002G030082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082P02AtanUp_exact : rup q11EdgeS002G030082P02AtanRatio = q11EdgeS002G030082P02AtanUp := by
  have hBridge1 : q11EdgeS002G030082P02AtanRatio = N3.frac (60796600287500000000) (594283491556876164581) := rfl
  have hInt2 : 0 < (594283491556876164581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112482628064 : Int)-1) * 594283491556876164581 < (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582852154885402763396 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 ≤ (112482628064 : Int) * 594283491556876164581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11431336671473401184 rfl
  have hBridge5 : (rup q11EdgeS002G030082P02AtanRatio) = N3.frac (112482628064) 1099511627776 := root129_rup_cert (112482628064 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P02AtanUp = N3.frac (3515082127) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112482628064 : Int) * 34359738368 = (3515082127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082P02AtanRatio) = q11EdgeS002G030082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082P02AtanH0 : Rat := ((8916476232721157302713142528711181833596973669271000704158992132408073591608818474337790806936224272645350477675642657355013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G030082P02AtanH1 : Rat := ((2451688058347554599595270118149358305995314917039325089666201546766041356900800065018649706467482683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G030082P02AtanH2 : Rat := ((1215345633862794808462732220887145866095605887995424009907649502125061563013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G030082P02AtanH3 : Rat := ((143520975076631438793920074906025572257184659001279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G030082P02AtanH4 : Rat := ((13184312941217288165580215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G030082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P02AtanP1 : Rat := ((12652341615959195131969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G030082P02AtanP2 : Rat := ((160081748366932937196153646481063027325816961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G030082P02AtanP3 : Rat := ((2025408966818453524951724688235989435847919922488325668067133526209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G030082P02AtanP4 : Rat := ((25626166160214036104908769609921672876565685315220052611223803917459328119358586075275521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G030082P02AtanP5 : Rat := ((324231008566361300149155755872993396621283014261343734908905774112168621883701905126406228493213564133630230849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G030082P02AtanP6 : Rat := ((4102281482868595372052921973939358881330191323906654942585984472774399958749268989562129670417864662536652743462917775565254489911681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G030082P02AtanH6_exact : hsum (-q11EdgeS002G030082P02AtanDown ^ 2) 6 0 = q11EdgeS002G030082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge8 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (-12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082P02AtanH5_exact : hsum (-q11EdgeS002G030082P02AtanDown ^ 2) 5 1 = q11EdgeS002G030082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge8 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (-12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12652341615959195131969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH6)) = q11EdgeS002G030082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P02AtanDown ^ 2) 5 0 q11EdgeS002G030082P02AtanH6 q11EdgeS002G030082P02AtanH5 q11EdgeS002G030082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6afc11d1c6823b9a : q11EdgeS002G030082P02AtanH4 = N3.frac (13184312941217288165580215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanH4_exact : hsum (-q11EdgeS002G030082P02AtanDown ^ 2) 4 2 = q11EdgeS002G030082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge8 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (-12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P02AtanH4 = N3.frac (13184312941217288165580215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6afc11d1c6823b9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12652341615959195131969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12652341615959195131969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH5) = N3.frac (-12652341615959195131969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12652341615959195131969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13184312941217288165580215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH5)) = N3.frac (13184312941217288165580215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13184312941217288165580215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13184312941217288165580215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH5)) = q11EdgeS002G030082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P02AtanDown ^ 2) 4 1 q11EdgeS002G030082P02AtanH5 q11EdgeS002G030082P02AtanH4 q11EdgeS002G030082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7a1f3c43dc224280 : q11EdgeS002G030082P02AtanH3 = N3.frac (143520975076631438793920074906025572257184659001279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanH3_exact : hsum (-q11EdgeS002G030082P02AtanDown ^ 2) 3 3 = q11EdgeS002G030082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge8 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (-12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P02AtanH3 = N3.frac (143520975076631438793920074906025572257184659001279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a1f3c43dc224280
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P02AtanH4 = N3.frac (13184312941217288165580215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6afc11d1c6823b9a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12652341615959195131969 : Int) * (13184312941217288165580215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-166812431303992872606389076126635241250380393335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH4) = N3.frac (-166812431303992872606389076126635241250380393335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-166812431303992872606389076126635241250380393335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143520975076631438793920074906025572257184659001279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH4)) = N3.frac (143520975076631438793920074906025572257184659001279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143520975076631438793920074906025572257184659001279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143520975076631438793920074906025572257184659001279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH4)) = q11EdgeS002G030082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P02AtanDown ^ 2) 3 2 q11EdgeS002G030082P02AtanH4 q11EdgeS002G030082P02AtanH3 q11EdgeS002G030082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_31bbee66c5572e9b : q11EdgeS002G030082P02AtanH2 = N3.frac (1215345633862794808462732220887145866095605887995424009907649502125061563013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanH2_exact : hsum (-q11EdgeS002G030082P02AtanDown ^ 2) 2 4 = q11EdgeS002G030082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge8 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (-12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P02AtanH2 = N3.frac (1215345633862794808462732220887145866095605887995424009907649502125061563013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31bbee66c5572e9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P02AtanH3 = N3.frac (143520975076631438793920074906025572257184659001279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a1f3c43dc224280
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12652341615959195131969 : Int) * (143520975076631438793920074906025572257184659001279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1815876405725106387698589425539333074568090507875985614124719074144788351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH3) = N3.frac (-1815876405725106387698589425539333074568090507875985614124719074144788351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1815876405725106387698589425539333074568090507875985614124719074144788351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215345633862794808462732220887145866095605887995424009907649502125061563013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH3)) = N3.frac (1215345633862794808462732220887145866095605887995424009907649502125061563013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215345633862794808462732220887145866095605887995424009907649502125061563013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215345633862794808462732220887145866095605887995424009907649502125061563013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH3)) = q11EdgeS002G030082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P02AtanDown ^ 2) 2 3 q11EdgeS002G030082P02AtanH3 q11EdgeS002G030082P02AtanH2 q11EdgeS002G030082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4d721fa52559731 : q11EdgeS002G030082P02AtanH1 = N3.frac (2451688058347554599595270118149358305995314917039325089666201546766041356900800065018649706467482683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanH1_exact : hsum (-q11EdgeS002G030082P02AtanDown ^ 2) 1 5 = q11EdgeS002G030082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge8 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (-12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P02AtanH1 = N3.frac (2451688058347554599595270118149358305995314917039325089666201546766041356900800065018649706467482683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4d721fa52559731
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P02AtanH2 = N3.frac (1215345633862794808462732220887145866095605887995424009907649502125061563013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31bbee66c5572e9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12652341615959195131969 : Int) * (1215345633862794808462732220887145866095605887995424009907649502125061563013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15376968141096545570979952476474386370808806282608859622631510268622426375839770257871503944262597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH2) = N3.frac (-15376968141096545570979952476474386370808806282608859622631510268622426375839770257871503944262597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15376968141096545570979952476474386370808806282608859622631510268622426375839770257871503944262597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451688058347554599595270118149358305995314917039325089666201546766041356900800065018649706467482683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH2)) = N3.frac (2451688058347554599595270118149358305995314917039325089666201546766041356900800065018649706467482683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451688058347554599595270118149358305995314917039325089666201546766041356900800065018649706467482683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451688058347554599595270118149358305995314917039325089666201546766041356900800065018649706467482683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH2)) = q11EdgeS002G030082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P02AtanDown ^ 2) 1 4 q11EdgeS002G030082P02AtanH2 q11EdgeS002G030082P02AtanH1 q11EdgeS002G030082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c57c88786b857616 : q11EdgeS002G030082P02AtanH0 = N3.frac (8916476232721157302713142528711181833596973669271000704158992132408073591608818474337790806936224272645350477675642657355013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanH0_exact : hsum (-q11EdgeS002G030082P02AtanDown ^ 2) 0 6 = q11EdgeS002G030082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge8 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (-12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P02AtanH0 = N3.frac (8916476232721157302713142528711181833596973669271000704158992132408073591608818474337790806936224272645350477675642657355013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c57c88786b857616
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P02AtanH1 = N3.frac (2451688058347554599595270118149358305995314917039325089666201546766041356900800065018649706467482683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4d721fa52559731
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12652341615959195131969 : Int) * (2451688058347554599595270118149358305995314917039325089666201546766041356900800065018649706467482683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-31019594849980960444617402279254310955456902882258767799242538005270418679536265053930342179453313280054013209927407192827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH1) = N3.frac (-31019594849980960444617402279254310955456902882258767799242538005270418679536265053930342179453313280054013209927407192827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-31019594849980960444617402279254310955456902882258767799242538005270418679536265053930342179453313280054013209927407192827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8916476232721157302713142528711181833596973669271000704158992132408073591608818474337790806936224272645350477675642657355013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH1)) = N3.frac (8916476232721157302713142528711181833596973669271000704158992132408073591608818474337790806936224272645350477675642657355013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8916476232721157302713142528711181833596973669271000704158992132408073591608818474337790806936224272645350477675642657355013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8916476232721157302713142528711181833596973669271000704158992132408073591608818474337790806936224272645350477675642657355013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P02AtanDown ^ 2)) * q11EdgeS002G030082P02AtanH1)) = q11EdgeS002G030082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P02AtanDown ^ 2) 0 5 q11EdgeS002G030082P02AtanH1 q11EdgeS002G030082P02AtanH0 q11EdgeS002G030082P02AtanH1_exact hBridge33
theorem q11EdgeS002G030082P02AtanP0_exact : (q11EdgeS002G030082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_90e747a7f05c4e00 : q11EdgeS002G030082P02AtanP1 = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanP1_exact : (q11EdgeS002G030082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G030082P02AtanP1 = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90e747a7f05c4e00
  have hBridge2 : q11EdgeS002G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge10 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12652341615959195131969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P02AtanP0 * (q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12652341615959195131969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12652341615959195131969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P02AtanP0 * (q11EdgeS002G030082P02AtanDown ^ 2)) = q11EdgeS002G030082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02AtanDown ^ 2) 0 q11EdgeS002G030082P02AtanP0 q11EdgeS002G030082P02AtanP1 q11EdgeS002G030082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b62c60f486fa239d : q11EdgeS002G030082P02AtanP2 = N3.frac (160081748366932937196153646481063027325816961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanP2_exact : (q11EdgeS002G030082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G030082P02AtanP2 = N3.frac (160081748366932937196153646481063027325816961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b62c60f486fa239d
  have hBridge2 : q11EdgeS002G030082P02AtanP1 = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90e747a7f05c4e00
  have hBridge3 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge10 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12652341615959195131969 : Int) * (12652341615959195131969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (160081748366932937196153646481063027325816961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P02AtanP1 * (q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (160081748366932937196153646481063027325816961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160081748366932937196153646481063027325816961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (160081748366932937196153646481063027325816961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P02AtanP1 * (q11EdgeS002G030082P02AtanDown ^ 2)) = q11EdgeS002G030082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02AtanDown ^ 2) 1 q11EdgeS002G030082P02AtanP1 q11EdgeS002G030082P02AtanP2 q11EdgeS002G030082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9e63658db0e2f57a : q11EdgeS002G030082P02AtanP3 = N3.frac (2025408966818453524951724688235989435847919922488325668067133526209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanP3_exact : (q11EdgeS002G030082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G030082P02AtanP3 = N3.frac (2025408966818453524951724688235989435847919922488325668067133526209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e63658db0e2f57a
  have hBridge2 : q11EdgeS002G030082P02AtanP2 = N3.frac (160081748366932937196153646481063027325816961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b62c60f486fa239d
  have hBridge3 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge10 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160081748366932937196153646481063027325816961 : Int) * (12652341615959195131969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2025408966818453524951724688235989435847919922488325668067133526209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P02AtanP2 * (q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (2025408966818453524951724688235989435847919922488325668067133526209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2025408966818453524951724688235989435847919922488325668067133526209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2025408966818453524951724688235989435847919922488325668067133526209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P02AtanP2 * (q11EdgeS002G030082P02AtanDown ^ 2)) = q11EdgeS002G030082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02AtanDown ^ 2) 2 q11EdgeS002G030082P02AtanP2 q11EdgeS002G030082P02AtanP3 q11EdgeS002G030082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_284c1319fdf7d8b7 : q11EdgeS002G030082P02AtanP4 = N3.frac (25626166160214036104908769609921672876565685315220052611223803917459328119358586075275521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanP4_exact : (q11EdgeS002G030082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G030082P02AtanP4 = N3.frac (25626166160214036104908769609921672876565685315220052611223803917459328119358586075275521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_284c1319fdf7d8b7
  have hBridge2 : q11EdgeS002G030082P02AtanP3 = N3.frac (2025408966818453524951724688235989435847919922488325668067133526209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e63658db0e2f57a
  have hBridge3 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge10 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2025408966818453524951724688235989435847919922488325668067133526209 : Int) * (12652341615959195131969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25626166160214036104908769609921672876565685315220052611223803917459328119358586075275521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P02AtanP3 * (q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (25626166160214036104908769609921672876565685315220052611223803917459328119358586075275521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25626166160214036104908769609921672876565685315220052611223803917459328119358586075275521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25626166160214036104908769609921672876565685315220052611223803917459328119358586075275521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P02AtanP3 * (q11EdgeS002G030082P02AtanDown ^ 2)) = q11EdgeS002G030082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02AtanDown ^ 2) 3 q11EdgeS002G030082P02AtanP3 q11EdgeS002G030082P02AtanP4 q11EdgeS002G030082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_22111fda2581a765 : q11EdgeS002G030082P02AtanP5 = N3.frac (324231008566361300149155755872993396621283014261343734908905774112168621883701905126406228493213564133630230849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanP5_exact : (q11EdgeS002G030082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G030082P02AtanP5 = N3.frac (324231008566361300149155755872993396621283014261343734908905774112168621883701905126406228493213564133630230849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_22111fda2581a765
  have hBridge2 : q11EdgeS002G030082P02AtanP4 = N3.frac (25626166160214036104908769609921672876565685315220052611223803917459328119358586075275521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_284c1319fdf7d8b7
  have hBridge3 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge10 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25626166160214036104908769609921672876565685315220052611223803917459328119358586075275521 : Int) * (12652341615959195131969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (324231008566361300149155755872993396621283014261343734908905774112168621883701905126406228493213564133630230849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P02AtanP4 * (q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (324231008566361300149155755872993396621283014261343734908905774112168621883701905126406228493213564133630230849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324231008566361300149155755872993396621283014261343734908905774112168621883701905126406228493213564133630230849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (324231008566361300149155755872993396621283014261343734908905774112168621883701905126406228493213564133630230849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P02AtanP4 * (q11EdgeS002G030082P02AtanDown ^ 2)) = q11EdgeS002G030082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02AtanDown ^ 2) 4 q11EdgeS002G030082P02AtanP4 q11EdgeS002G030082P02AtanP5 q11EdgeS002G030082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_878879aab7cbfc1d : q11EdgeS002G030082P02AtanP6 = N3.frac (4102281482868595372052921973939358881330191323906654942585984472774399958749268989562129670417864662536652743462917775565254489911681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanP6_exact : (q11EdgeS002G030082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G030082P02AtanP6 = N3.frac (4102281482868595372052921973939358881330191323906654942585984472774399958749268989562129670417864662536652743462917775565254489911681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_878879aab7cbfc1d
  have hBridge2 : q11EdgeS002G030082P02AtanP5 = N3.frac (324231008566361300149155755872993396621283014261343734908905774112168621883701905126406228493213564133630230849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_22111fda2581a765
  have hBridge3 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112482628063 : Int) * (112482628063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12652341615959195131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P02AtanDown ^ 2) = (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanDown) := pow_two q11EdgeS002G030082P02AtanDown
  have hBridge10 : (q11EdgeS002G030082P02AtanDown ^ 2) = N3.frac (12652341615959195131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324231008566361300149155755872993396621283014261343734908905774112168621883701905126406228493213564133630230849 : Int) * (12652341615959195131969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4102281482868595372052921973939358881330191323906654942585984472774399958749268989562129670417864662536652743462917775565254489911681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P02AtanP5 * (q11EdgeS002G030082P02AtanDown ^ 2)) = N3.frac (4102281482868595372052921973939358881330191323906654942585984472774399958749268989562129670417864662536652743462917775565254489911681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4102281482868595372052921973939358881330191323906654942585984472774399958749268989562129670417864662536652743462917775565254489911681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4102281482868595372052921973939358881330191323906654942585984472774399958749268989562129670417864662536652743462917775565254489911681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P02AtanP5 * (q11EdgeS002G030082P02AtanDown ^ 2)) = q11EdgeS002G030082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P02AtanDown ^ 2) 5 q11EdgeS002G030082P02AtanP5 q11EdgeS002G030082P02AtanP6 q11EdgeS002G030082P02AtanP5_exact hBridge19
def q11EdgeS002G030082P02AtanSeries : QI := ⟨((1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Rat) / (3465 * 2 ^ 520)), ((1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G030082P02AtanShifted : QI := ⟨((1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Rat) / (3465 * 2 ^ 520)), ((1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G030082P02AtanPositive : QI := ⟨((333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889 : Rat) / (66089630126953125 * 2 ^ 520)), ((333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS002G030082P02AtanValue : QI := ⟨((1615016158123 : Rat) / 1099511627776), ((1615016158125 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e8475d2d399d479d : q11EdgeS002G030082P02AtanSeries.lo = N3.frac (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7afc328265de953 : q11EdgeS002G030082P02AtanSeries.hi = N3.frac (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanSeries_exact : atser q11EdgeS002G030082P02AtanRatio = q11EdgeS002G030082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082P02AtanRatio q11EdgeS002G030082P02AtanDown q11EdgeS002G030082P02AtanUp q11EdgeS002G030082P02AtanH0 q11EdgeS002G030082P02AtanP6 q11EdgeS002G030082P02AtanSeries
    q11EdgeS002G030082P02AtanDown_exact q11EdgeS002G030082P02AtanUp_exact q11EdgeS002G030082P02AtanH0_exact q11EdgeS002G030082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P02AtanDown = N3.frac (112482628063) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082P02AtanUp = N3.frac (3515082127) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G030082P02AtanH0 = N3.frac (8916476232721157302713142528711181833596973669271000704158992132408073591608818474337790806936224272645350477675642657355013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c57c88786b857616
  have hBridge7 : q11EdgeS002G030082P02AtanP6 = N3.frac (4102281482868595372052921973939358881330191323906654942585984472774399958749268989562129670417864662536652743462917775565254489911681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_878879aab7cbfc1d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (112482628063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112482628063 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (112482628063 : Int) * (8916476232721157302713142528711181833596973669271000704158992132408073591608818474337790806936224272645350477675642657355013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1002948679717753367271998711838927164937650746683014344557727009246600590343267286239820833561707955421519662886668697781760878627529819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanH0) = N3.frac (1002948679717753367271998711838927164937650746683014344557727009246600590343267286239820833561707955421519662886668697781760878627529819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (112482628063 : Int) * (4102281482868595372052921973939358881330191323906654942585984472774399958749268989562129670417864662536652743462917775565254489911681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (461435402247240319537871927146980683965339665379621828037379910847775980267996566426056860947789444626781320647927934781657830374676399642103903 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanP6) = N3.frac (461435402247240319537871927146980683965339665379621828037379910847775980267996566426056860947789444626781320647927934781657830374676399642103903) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (461435402247240319537871927146980683965339665379621828037379910847775980267996566426056860947789444626781320647927934781657830374676399642103903 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35495030942095409195220917472844667997333820413817063695183070065213536943692043571235143149829957278983178511379071906281371567282799972469531 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanP6) / (13 : Rat)) = N3.frac (35495030942095409195220917472844667997333820413817063695183070065213536943692043571235143149829957278983178511379071906281371567282799972469531) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((1002948679717753367271998711838927164937650746683014344557727009246600590343267286239820833561707955421519662886668697781760878627529819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (35495030942095409195220917472844667997333820413817063695183070065213536943692043571235143149829957278983178511379071906281371567282799972469531 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanH0) - ((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanP6) / (13 : Rat))) = N3.frac (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((1002948679717753367271998711838927164937650746683014344557727009246600590343267286239820833561707955421519662886668697781760878627529819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (35495030942095409195220917472844667997333820413817063695183070065213536943692043571235143149829957278983178511379071906281371567282799972469531 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1212490554659318187939094791180152862905935706407691681132206993672862485777519771691214891646874570785506065113071665713559388729016822755063072439918610387059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanH0) + ((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanP6) / (13 : Rat))) = N3.frac (1212490554659318187939094791180152862905935706407691681132206993672862485777519771691214891646874570785506065113071665713559388729016822755063072439918610387059) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3515082127 : Int) * 1099511627776 - (112482628063 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G030082P02AtanUp - q11EdgeS002G030082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1212490554659318187939094791180152862905935706407691681132206993672862485777519771691214891646874570785506065113071665713559388729016822755063072439918610387059 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanH0) + ((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P02AtanUp - q11EdgeS002G030082P02AtanDown)) = N3.frac (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082P02AtanSeries.lo = N3.frac (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8475d2d399d479d
  have hBridge52 : q11EdgeS002G030082P02AtanSeries.hi = N3.frac (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7afc328265de953
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanH0) - ((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanP6) / (13 : Rat))) = q11EdgeS002G030082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanH0) + ((q11EdgeS002G030082P02AtanDown * q11EdgeS002G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P02AtanUp - q11EdgeS002G030082P02AtanDown)) = q11EdgeS002G030082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7a0848ba12246e48 : q11EdgeS002G030082P02AtanShifted.lo = N3.frac (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36e55a7f3874d03f : q11EdgeS002G030082P02AtanShifted.hi = N3.frac (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanShifted_exact : atanS q11EdgeS002G030082P02AtanReduced = q11EdgeS002G030082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082P02AtanReduced q11EdgeS002G030082P02AtanRatio q11EdgeS002G030082P02AtanIndex q11EdgeS002G030082P02AtanSeries q11EdgeS002G030082P02AtanShifted
    q11EdgeS002G030082P02AtanIndex_exact q11EdgeS002G030082P02AtanRatio_exact q11EdgeS002G030082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P02AtanSeries.lo = N3.frac (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8475d2d399d479d
  have hBridge5 : q11EdgeS002G030082P02AtanSeries.hi = N3.frac (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7afc328265de953
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082P02AtanSeries.lo) = N3.frac (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082P02AtanSeries.hi) = N3.frac (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082P02AtanShifted.lo = N3.frac (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a0848ba12246e48
  have hBridge17 : q11EdgeS002G030082P02AtanShifted.hi = N3.frac (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36e55a7f3874d03f
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082P02AtanSeries.lo) = q11EdgeS002G030082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082P02AtanSeries.hi) = q11EdgeS002G030082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ce0e0f171b4e2706 : q11EdgeS002G030082P02AtanPositive.lo = N3.frac (333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93e83bf958766733 : q11EdgeS002G030082P02AtanPositive.hi = N3.frac (333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P02AtanPositive_exact : atanP q11EdgeS002G030082P02AtanMagnitude = q11EdgeS002G030082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082P02AtanMagnitude q11EdgeS002G030082P02AtanReduced q11EdgeS002G030082P02AtanShifted q11EdgeS002G030082P02AtanPositive
    q11EdgeS002G030082P02AtanReduced_exact q11EdgeS002G030082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P02AtanMagnitude = N3.frac (594283491556876164581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (1 : Int) * 60796600287500000000 < (594283491556876164581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533486891269376164580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082P02AtanShifted.lo = N3.frac (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a0848ba12246e48
  have hBridge24 : q11EdgeS002G030082P02AtanShifted.hi = N3.frac (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36e55a7f3874d03f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1212490554670135046665939704261890097307169027657110573696541118710589464642621684766225379520591431432621064793140466029895062677349549990791806348504905846899 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P02AtanShifted.hi) = N3.frac (333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1212490554659072207374666069994429981947848892858470157756739241421454867101967841880195105784925911243477743509128312286475531760706292850101802636109396537229 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P02AtanShifted.lo) = N3.frac (333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082P02AtanPositive.lo = N3.frac (333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce0e0f171b4e2706
  have hBridge46 : q11EdgeS002G030082P02AtanPositive.hi = N3.frac (333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e83bf958766733
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P02AtanShifted.hi) = q11EdgeS002G030082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P02AtanShifted.lo) = q11EdgeS002G030082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082P02AtanValue_exact : atanI q11EdgeS002G030082P02AtanArgument = q11EdgeS002G030082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082P02AtanArgument q11EdgeS002G030082P02AtanMagnitude q11EdgeS002G030082P02AtanPositive q11EdgeS002G030082P02AtanValue
    q11EdgeS002G030082P02AtanMagnitude_exact q11EdgeS002G030082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P02AtanArgument = N3.frac (594283491556876164581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (0 : Int) * 60796600287500000000 ≤ (594283491556876164581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594283491556876164581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P02AtanPositive.lo = N3.frac (333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce0e0f171b4e2706
  have hBridge10 : q11EdgeS002G030082P02AtanPositive.hi = N3.frac (333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e83bf958766733
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1615016158123 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 100128917642548523193981336479986229360605363249624392416003040787699827594132355707382020563825410377153136570139016486712557108233431183096325963298384812316365288441380864 rfl
  have hInt13 : (333202393035756895625446230615353671233454736656001752362738914293865789281859317631202530447719107680835522215424203146207324223875627175632915446254902855348295698797588889 : Int) * 1099511627776 < ((1615016158123 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126717051484654108397932709510166391888007930541159997495189051021362244496711590946028596834359747713403310639900896434226198770396426555499340998645371987683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS002G030082P02AtanPositive.lo) = N3.frac (1615016158123) 1099511627776 := root129_rdn_cert (1615016158123 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1615016158125 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105287505216175641962166486265204275774929696427393909304734234689940079392531392669092010775101275648681797435254741002388193348880131449660350273078386820452188709084725247 rfl
  have hInt17 : (333202393035967902540552812188808366401289034798829415492247855192315228915219863411407781026825394983628166604981889071231554422050522654328528791085283385451910935462776423 : Int) * 1099511627776 ≤ (1615016158125 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121558463911026989629747559724948345473683597363390480606457857119121992698312553984318606623083882441874649774785171918550562529749726288935316688865369979547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS002G030082P02AtanPositive.hi) = N3.frac (1615016158125) 1099511627776 := root129_rup_cert (1615016158125 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082P02AtanValue.lo = N3.frac (1615016158123) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G030082P02AtanValue.hi = N3.frac (1615016158125) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615016158123 : Int) * 1099511627776 = (1615016158123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082P02AtanPositive.lo) = q11EdgeS002G030082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615016158125 : Int) * 1099511627776 = (1615016158125 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082P02AtanPositive.hi) = q11EdgeS002G030082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082P02 : EV := ⟨⟨((-433808831921 : Rat) / 1099511627776), ((-433808831917 : Rat) / 1099511627776)⟩, ⟨((704529772865 : Rat) / 1099511627776), ((352264886433 : Rat) / 549755813888)⟩, ⟨((1615016158123 : Rat) / 1099511627776), ((1615016158125 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G030082P02AtU_exact : edge q11EdgeS002G030082P02U q11EdgeS002G030082Y = q11EdgeS002G030082P02 := by
  refine q11Edge082_exact q11EdgeS002G030082P02U q11EdgeS002G030082Y q11EdgeS002G030082P02LogArgument q11EdgeS002G030082P02AtanArgument q11EdgeS002G030082P02LogValue q11EdgeS002G030082P02AtanValue q11EdgeS002G030082P02
    q11EdgeS002G030082P02LogArgument_exact q11EdgeS002G030082P02AtanArgument_exact q11EdgeS002G030082P02LogValue_exact q11EdgeS002G030082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P02U = N3.frac (594283491556876164581) (314755472843930845000) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (314755472843930845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314755472843930844999 rfl
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (594283491556876164581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594283491556876164581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082P02LogValue.lo = N3.frac (704529772865) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G030082P02LogValue.hi = N3.frac (352264886433) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (704529772865 : Int) * (1099511627776 : Int) = (704529772865 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.lo) = N3.frac (704529772865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (352264886433 : Int) * (549755813888 : Int) = (352264886433 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.hi) = N3.frac (352264886433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082P02AtanValue.lo = N3.frac (1615016158123) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G030082P02AtanValue.hi = N3.frac (1615016158125) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((704529772865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-394981854911 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.lo) - (1 : Rat)) = N3.frac (-394981854911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (594283491556876164581 : Int) * (-394981854911 : Int) * (346077302298034967388325150720000 : Int) = (-234731195838120554742926699107291 : Int) * 314755472843930845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.lo) - (1 : Rat))) = N3.frac (-234731195838120554742926699107291) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (1615016158123 : Int) * (2162983139362718546177032192 : Int) = (613671823895362045377265625 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082P02AtanValue.lo) = N3.frac (613671823895362045377265625) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-234731195838120554742926699107291 : Int) * 2162983139362718546177032192 + (613671823895362045377265625 : Int) * 346077302298034967388325150720000) * (346077302298034967388325150720000 : Int) = (-136543704014862627482564199107291 : Int) * 346077302298034967388325150720000 * 2162983139362718546177032192 := rfl
  have hBridge57 : ((q11EdgeS002G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P02AtanValue.lo)) = N3.frac (-136543704014862627482564199107291) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((352264886433 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-197490927455 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.hi) - (1 : Rat)) = N3.frac (-197490927455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34607730229803496738832515072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (594283491556876164581 : Int) * (-197490927455 : Int) * (34607730229803496738832515072000 : Int) = (-23473119583752627125136982294271 : Int) * 314755472843930845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.hi) - (1 : Rat))) = N3.frac (-23473119583752627125136982294271) (34607730229803496738832515072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (1615016158125 : Int) * (2162983139362718546177032192 : Int) = (613671823896122002880859375 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082P02AtanValue.hi) = N3.frac (613671823896122002880859375) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34607730229803496738832515072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34607730229803496738832515072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-23473119583752627125136982294271 : Int) * 2162983139362718546177032192 + (613671823896122002880859375 : Int) * 34607730229803496738832515072000) * (34607730229803496738832515072000 : Int) = (-13654370401414675079043232294271 : Int) * 34607730229803496738832515072000 * 2162983139362718546177032192 := rfl
  have hBridge77 : ((q11EdgeS002G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P02AtanValue.hi)) = N3.frac (-13654370401414675079043232294271) (34607730229803496738832515072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346077302298034967388325150720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-433808831921 : Int) * 346077302298034967388325150720000 ≤ (-136543704014862627482564199107291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335404175960186027510178653405184 rfl
  have hInt80 : (-136543704014862627482564199107291 : Int) * 1099511627776 < ((-433808831921 : Int)+1) * 346077302298034967388325150720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10673126337848939878146497314815 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P02AtanValue.lo))) = N3.frac (-433808831921) 1099511627776 := root129_rdn_cert (-433808831921 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34607730229803496738832515072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-433808831917 : Int)-1) * 34607730229803496738832515072000 < (-13654370401414675079043232294271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8428701611889869872051418824703 rfl
  have hInt84 : (-13654370401414675079043232294271 : Int) * 1099511627776 ≤ (-433808831917 : Int) * 34607730229803496738832515072000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26179028617913626866781096247296 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P02AtanValue.hi))) = N3.frac (-433808831917) 1099511627776 := root129_rup_cert (-433808831917 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082P02.g.lo = N3.frac (-433808831921) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-433808831921 : Int) * 1099511627776 = (-433808831921 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P02AtanValue.lo))) = q11EdgeS002G030082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082P02.g.hi = N3.frac (-433808831917) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-433808831917 : Int) * 1099511627776 = (-433808831917 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P02AtanValue.hi))) = q11EdgeS002G030082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082P02.l.lo = N3.frac (704529772865) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (704529772865 : Int) * 1099511627776 = (704529772865 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.lo) = q11EdgeS002G030082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082P02.l.hi = N3.frac (352264886433) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (352264886433 : Int) * 549755813888 = (352264886433 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P02LogValue.hi) = q11EdgeS002G030082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082P02.a.lo = N3.frac (1615016158123) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1615016158123 : Int) * 1099511627776 = (1615016158123 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G030082P02AtanValue.lo = q11EdgeS002G030082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082P02.a.hi = N3.frac (1615016158125) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1615016158125 : Int) * 1099511627776 = (1615016158125 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G030082P02AtanValue.hi = q11EdgeS002G030082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082P02_exact : edge (q11EdgeS002G030082X - pinnedEdge 2) q11EdgeS002G030082Y = q11EdgeS002G030082P02 := by
  rw [q11EdgeS002G030082P02U_exact]
  exact q11EdgeS002G030082P02AtU_exact

end Li2Lean.P0.Q11Data
end
