/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082F01U : Rat := ((782070869133771837061 : Rat) / 200585915790318445000)
def q11EdgeS001G030082F01LogArgument : Rat := ((612249364546855066218840256408674733117721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082F01AtanArgument : Rat := ((41161624691251149319 : Rat) / 1304711470000000000)
theorem q11EdgeS001G030082F01U_exact : q11EdgeS001G030082X + frequencyEdge 1 = q11EdgeS001G030082F01U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 2 + (3 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (782070869133771837061 : Int) * 200585915790318445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G030082X + frequencyEdge 1) = N3.frac (782070869133771837061) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082F01U = N3.frac (782070869133771837061) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (782070869133771837061 : Int) * 200585915790318445000 = (782070869133771837061 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X + frequencyEdge 1) = q11EdgeS001G030082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082F01LogArgument_exact : q11EdgeS001G030082F01U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082F01LogArgument := by
  have hBridge1 : q11EdgeS001G030082F01U = N3.frac (782070869133771837061) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (782070869133771837061 : Int) * (782070869133771837061 : Int) * (40234709613440722488007594507218025000000 : Int) = (611634844347653274733940256408674733117721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082F01U * q11EdgeS001G030082F01U) = N3.frac (611634844347653274733940256408674733117721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01U ^ 2) = (q11EdgeS001G030082F01U * q11EdgeS001G030082F01U) := pow_two q11EdgeS001G030082F01U
  have hBridge8 : (q11EdgeS001G030082F01U ^ 2) = N3.frac (611634844347653274733940256408674733117721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((611634844347653274733940256408674733117721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (612249364546855066218840256408674733117721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082F01U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (612249364546855066218840256408674733117721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082F01LogArgument = N3.frac (612249364546855066218840256408674733117721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (612249364546855066218840256408674733117721 : Int) * 40234709613440722488007594507218025000000 = (612249364546855066218840256408674733117721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082F01U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082F01AtanArgument_exact : q11EdgeS001G030082F01U / q11EdgeS001G030082Y = q11EdgeS001G030082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G030082F01U = N3.frac (782070869133771837061) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304711470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (782070869133771837061 : Int) * 40117183158063689 * (1304711470000000000 : Int) = (41161624691251149319 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082F01U / q11EdgeS001G030082Y) = N3.frac (41161624691251149319) (1304711470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082F01AtanArgument = N3.frac (41161624691251149319) (1304711470000000000) := rfl
  have hInt10 : (1304711470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1304711470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (41161624691251149319 : Int) * 1304711470000000000 = (41161624691251149319 : Int) * 1304711470000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082F01U / q11EdgeS001G030082Y) = q11EdgeS001G030082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082F01LogK : Int := 4
def q11EdgeS001G030082F01LogDown : Rat := ((522850250043 : Rat) / 549755813888)
def q11EdgeS001G030082F01LogUp : Rat := ((1045700500087 : Rat) / 1099511627776)
def q11EdgeS001G030082F01LogY : Rat := ((-26905563845 : Rat) / 1072606063931)
theorem q11EdgeS001G030082F01LogK_exact : logRed q11EdgeS001G030082F01LogArgument = q11EdgeS001G030082F01LogK := by
  have hBridge1 : q11EdgeS001G030082F01LogArgument = N3.frac (612249364546855066218840256408674733117721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10421816127664358804580298331747263407319 : Int) * 612249364546855066218840256408674733117721 + (158588203143266365314244527137942566628736 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082F01LogArgument.num = (612249364546855066218840256408674733117721 : Int) ∧ q11EdgeS001G030082F01LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (-10421816127664358804580298331747263407319) (158588203143266365314244527137942566628736) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 612249364546855066218840256408674733117721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (612249364546855066218840256408674733117721 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 612249364546855066218840256408674733117721 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (643755353815051559808121512115488400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (612249364546855066218840256408674733117721 : Int) * 1 * (643755353815051559808121512115488400000000 : Int) = (612249364546855066218840256408674733117721 : Int) * 40234709613440722488007594507218025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082F01LogArgument / pow2z (4 : Int)) = N3.frac (612249364546855066218840256408674733117721) (643755353815051559808121512115488400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (643755353815051559808121512115488400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643755353815051559808121512115488399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (612249364546855066218840256408674733117721 : Int) * 3 ≤ (4 : Int) * 643755353815051559808121512115488400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 738273321619641040575965279235929400646837 rfl
  have hBridge42 : (q11EdgeS001G030082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (643755353815051559808121512115488400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643755353815051559808121512115488399999999 rfl
  have hInt45 : (2 : Int) * 643755353815051559808121512115488400000000 ≤ (612249364546855066218840256408674733117721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 549237386010462079040277744995047399353163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G030082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 612249364546855066218840256408674733117721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G030082F01LogDown_exact : rdn (q11EdgeS001G030082F01LogArgument / pow2z q11EdgeS001G030082F01LogK) = q11EdgeS001G030082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F01LogArgument = N3.frac (612249364546855066218840256408674733117721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (643755353815051559808121512115488400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612249364546855066218840256408674733117721 : Int) * 1 * (643755353815051559808121512115488400000000 : Int) = (612249364546855066218840256408674733117721 : Int) * 40234709613440722488007594507218025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F01LogArgument / pow2z q11EdgeS001G030082F01LogK) = N3.frac (612249364546855066218840256408674733117721) (643755353815051559808121512115488400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (643755353815051559808121512115488400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045700500086 : Int) * 643755353815051559808121512115488400000000 ≤ (612249364546855066218840256408674733117721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294954434602316339398444031055789741418496 rfl
  have hInt18 : (612249364546855066218840256408674733117721 : Int) * 1099511627776 < ((1045700500086 : Int)+1) * 643755353815051559808121512115488400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348800919212735220409677481059698658581503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082F01LogArgument / pow2z q11EdgeS001G030082F01LogK)) = N3.frac (1045700500086) 1099511627776 := root129_rdn_cert (1045700500086 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F01LogDown = N3.frac (522850250043) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045700500086 : Int) * 549755813888 = (522850250043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082F01LogArgument / pow2z q11EdgeS001G030082F01LogK)) = q11EdgeS001G030082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F01LogUp_exact : rup (q11EdgeS001G030082F01LogArgument / pow2z q11EdgeS001G030082F01LogK) = q11EdgeS001G030082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F01LogArgument = N3.frac (612249364546855066218840256408674733117721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (643755353815051559808121512115488400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612249364546855066218840256408674733117721 : Int) * 1 * (643755353815051559808121512115488400000000 : Int) = (612249364546855066218840256408674733117721 : Int) * 40234709613440722488007594507218025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F01LogArgument / pow2z q11EdgeS001G030082F01LogK) = N3.frac (612249364546855066218840256408674733117721) (643755353815051559808121512115488400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (643755353815051559808121512115488400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045700500087 : Int)-1) * 643755353815051559808121512115488400000000 < (612249364546855066218840256408674733117721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294954434602316339398444031055789741418495 rfl
  have hInt18 : (612249364546855066218840256408674733117721 : Int) * 1099511627776 ≤ (1045700500087 : Int) * 643755353815051559808121512115488400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348800919212735220409677481059698658581504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082F01LogArgument / pow2z q11EdgeS001G030082F01LogK)) = N3.frac (1045700500087) 1099511627776 := root129_rup_cert (1045700500087 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F01LogUp = N3.frac (1045700500087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045700500087 : Int) * 1099511627776 = (1045700500087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082F01LogArgument / pow2z q11EdgeS001G030082F01LogK)) = q11EdgeS001G030082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F01LogY_exact : logCoordinate q11EdgeS001G030082F01LogDown = q11EdgeS001G030082F01LogY := by
  have hBridge1 : q11EdgeS001G030082F01LogDown = N3.frac (522850250043) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((522850250043 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-26905563845 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082F01LogDown - (1 : Rat)) = N3.frac (-26905563845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((522850250043 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1072606063931 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082F01LogDown + (1 : Rat)) = N3.frac (1072606063931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26905563845 : Int) * 549755813888 * (1072606063931 : Int) = (-26905563845 : Int) * 549755813888 * (1072606063931 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082F01LogDown - (1 : Rat)) / (q11EdgeS001G030082F01LogDown + (1 : Rat))) = N3.frac (-26905563845) (1072606063931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082F01LogDown = ((q11EdgeS001G030082F01LogDown - (1 : Rat)) / (q11EdgeS001G030082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082F01LogDown = N3.frac (-26905563845) (1072606063931) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt23 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26905563845 : Int) * 1072606063931 = (-26905563845 : Int) * 1072606063931 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082F01LogDown = q11EdgeS001G030082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082F01LogH0 : Rat := ((1397097860621582831934082026163492060017337386415202729477735267541966603760251178156127801657840314641664299081295163923868 : Rat) / 1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093)
def q11EdgeS001G030082F01LogH1 : Rat := ((404853563576578453027784833142055717453513095947577791596554599427081520650923442823358376051137511 : Rat) / 1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213)
def q11EdgeS001G030082F01LogH2 : Rat := ((1055771574140822566880177628533271841003803166619552350830991190397681767008 : Rat) / 5276485224468954011867601852149855865608975484642008819442001040206049635665)
def q11EdgeS001G030082F01LogH3 : Rat := ((131101839384539576506038334967418124211248222001279 : Rat) / 917263740607426428666268033622260472689531943642853)
def q11EdgeS001G030082F01LogH4 : Rat := ((12661836636489433391556596 : Rat) / 113897893069773693458103339)
def q11EdgeS001G030082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F01LogP1 : Rat := ((723909365817371184025 : Rat) / 1150483768381552459172761)
def q11EdgeS001G030082F01LogP2 : Rat := ((524044769918108535261767440724430415200625 : Rat) / 1323612901309417645983070755587677449768444363121)
def q11EdgeS001G030082F01LogP3 : Rat := ((379360917051328145832499252547866878193692483569382214170015625 : Rat) / 1522795158576898704723694618225066627881378206245889991180952681156147081)
def q11EdgeS001G030082F01LogP4 : Rat := ((274622920878523312399285828532818727277705721003243290683958811767749929059000390625 : Rat) / 1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641)
def q11EdgeS001G030082F01LogP5 : Rat := ((198802104492085915215546123636060907755985298833996903661472318484431044672833883137160606493093759765625 : Rat) / 2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801)
def q11EdgeS001G030082F01LogP6 : Rat := ((143914705386024673944487868251349040998365034987779948429980102108103726669779105605008042361389826923243291983092812744140625 : Rat) / 2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561)
theorem q11EdgeS001G030082F01LogH6_exact : hsum (q11EdgeS001G030082F01LogY ^ 2) 6 0 = q11EdgeS001G030082F01LogH6 := by
  have hBridge1 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt2 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge6 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge8 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082F01LogH5_exact : hsum (q11EdgeS001G030082F01LogY ^ 2) 5 1 = q11EdgeS001G030082F01LogH5 := by
  have hBridge1 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt2 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge6 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge8 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (723909365817371184025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1150483768381552459172761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH6)) = q11EdgeS001G030082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 5 0 q11EdgeS001G030082F01LogH6 q11EdgeS001G030082F01LogH5 q11EdgeS001G030082F01LogH6_exact hBridge32
theorem q11EdgeS001G030082F01LogH4_exact : hsum (q11EdgeS001G030082F01LogY ^ 2) 4 2 = q11EdgeS001G030082F01LogH4 := by
  have hBridge1 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt2 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge6 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge8 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F01LogH4 = N3.frac (12661836636489433391556596) (113897893069773693458103339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12655321452197077050900371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (723909365817371184025 : Int) * (1 : Int) * (12655321452197077050900371 : Int) = (723909365817371184025 : Int) * 1150483768381552459172761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH5) = N3.frac (723909365817371184025) (12655321452197077050900371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12655321452197077050900371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113897893069773693458103339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12655321452197077050900371 + (723909365817371184025 : Int) * 9) * (113897893069773693458103339 : Int) = (12661836636489433391556596 : Int) * 9 * 12655321452197077050900371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH5)) = N3.frac (12661836636489433391556596) (113897893069773693458103339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113897893069773693458103339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113897893069773693458103339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12661836636489433391556596 : Int) * 113897893069773693458103339 = (12661836636489433391556596 : Int) * 113897893069773693458103339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH5)) = q11EdgeS001G030082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 4 1 q11EdgeS001G030082F01LogH5 q11EdgeS001G030082F01LogH4 q11EdgeS001G030082F01LogH5_exact hBridge32
theorem q11EdgeS001G030082F01LogH3_exact : hsum (q11EdgeS001G030082F01LogY ^ 2) 3 3 = q11EdgeS001G030082F01LogH3 := by
  have hBridge1 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt2 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge6 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge8 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F01LogH3 = N3.frac (131101839384539576506038334967418124211248222001279) (917263740607426428666268033622260472689531943642853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F01LogH4 = N3.frac (12661836636489433391556596) (113897893069773693458103339) := rfl
  have hInt19 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113897893069773693458103339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131037677229632346952324004803180067527075991948979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (723909365817371184025 : Int) * (12661836636489433391556596 : Int) * (131037677229632346952324004803180067527075991948979 : Int) = (9166022129604221959190023462579526310318578900 : Int) * 1150483768381552459172761 * 113897893069773693458103339 := rfl
  have hBridge23 : ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH4) = N3.frac (9166022129604221959190023462579526310318578900) (131037677229632346952324004803180067527075991948979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131037677229632346952324004803180067527075991948979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (917263740607426428666268033622260472689531943642853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131037677229632346952324004803180067527075991948979 + (9166022129604221959190023462579526310318578900 : Int) * 7) * (917263740607426428666268033622260472689531943642853 : Int) = (131101839384539576506038334967418124211248222001279 : Int) * 7 * 131037677229632346952324004803180067527075991948979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH4)) = N3.frac (131101839384539576506038334967418124211248222001279) (917263740607426428666268033622260472689531943642853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (917263740607426428666268033622260472689531943642853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (917263740607426428666268033622260472689531943642853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131101839384539576506038334967418124211248222001279 : Int) * 917263740607426428666268033622260472689531943642853 = (131101839384539576506038334967418124211248222001279 : Int) * 917263740607426428666268033622260472689531943642853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH4)) = q11EdgeS001G030082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 3 2 q11EdgeS001G030082F01LogH4 q11EdgeS001G030082F01LogH3 q11EdgeS001G030082F01LogH4_exact hBridge32
theorem q11EdgeS001G030082F01LogH2_exact : hsum (q11EdgeS001G030082F01LogY ^ 2) 2 4 = q11EdgeS001G030082F01LogH2 := by
  have hBridge1 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt2 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge6 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge8 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F01LogH2 = N3.frac (1055771574140822566880177628533271841003803166619552350830991190397681767008) (5276485224468954011867601852149855865608975484642008819442001040206049635665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F01LogH3 = N3.frac (131101839384539576506038334967418124211248222001279) (917263740607426428666268033622260472689531943642853) := rfl
  have hInt19 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (917263740607426428666268033622260472689531943642853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1055297044893790802373520370429971173121795096928401763888400208041209927133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (723909365817371184025 : Int) * (131101839384539576506038334967418124211248222001279 : Int) * (1055297044893790802373520370429971173121795096928401763888400208041209927133 : Int) = (94905849406352901331451620660133576401613938230117388518196471294367975 : Int) * 1150483768381552459172761 * 917263740607426428666268033622260472689531943642853 := rfl
  have hBridge23 : ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH3) = N3.frac (94905849406352901331451620660133576401613938230117388518196471294367975) (1055297044893790802373520370429971173121795096928401763888400208041209927133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1055297044893790802373520370429971173121795096928401763888400208041209927133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5276485224468954011867601852149855865608975484642008819442001040206049635665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1055297044893790802373520370429971173121795096928401763888400208041209927133 + (94905849406352901331451620660133576401613938230117388518196471294367975 : Int) * 5) * (5276485224468954011867601852149855865608975484642008819442001040206049635665 : Int) = (1055771574140822566880177628533271841003803166619552350830991190397681767008 : Int) * 5 * 1055297044893790802373520370429971173121795096928401763888400208041209927133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH3)) = N3.frac (1055771574140822566880177628533271841003803166619552350830991190397681767008) (5276485224468954011867601852149855865608975484642008819442001040206049635665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5276485224468954011867601852149855865608975484642008819442001040206049635665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5276485224468954011867601852149855865608975484642008819442001040206049635665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1055771574140822566880177628533271841003803166619552350830991190397681767008 : Int) * 5276485224468954011867601852149855865608975484642008819442001040206049635665 = (1055771574140822566880177628533271841003803166619552350830991190397681767008 : Int) * 5276485224468954011867601852149855865608975484642008819442001040206049635665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH3)) = q11EdgeS001G030082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 2 3 q11EdgeS001G030082F01LogH3 q11EdgeS001G030082F01LogH2 q11EdgeS001G030082F01LogH3_exact hBridge32
theorem q11EdgeS001G030082F01LogH1_exact : hsum (q11EdgeS001G030082F01LogY ^ 2) 1 5 = q11EdgeS001G030082F01LogH1 := by
  have hBridge1 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt2 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge6 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge8 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F01LogH1 = N3.frac (404853563576578453027784833142055717453513095947577791596554599427081520650923442823358376051137511) (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F01LogH2 = N3.frac (1055771574140822566880177628533271841003803166619552350830991190397681767008) (5276485224468954011867601852149855865608975484642008819442001040206049635665) := rfl
  have hInt19 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5276485224468954011867601852149855865608975484642008819442001040206049635665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (723909365817371184025 : Int) * (1055771574140822566880177628533271841003803166619552350830991190397681767008 : Int) * (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 : Int) = (152856586136858109316664326347403447666000228344203895540437583335115873477307317286896628329440 : Int) * 1150483768381552459172761 * 5276485224468954011867601852149855865608975484642008819442001040206049635665 := rfl
  have hBridge23 : ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH2) = N3.frac (152856586136858109316664326347403447666000228344203895540437583335115873477307317286896628329440) (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 + (152856586136858109316664326347403447666000228344203895540437583335115873477307317286896628329440 : Int) * 3) * (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 : Int) = (404853563576578453027784833142055717453513095947577791596554599427081520650923442823358376051137511 : Int) * 3 * 1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH2)) = N3.frac (404853563576578453027784833142055717453513095947577791596554599427081520650923442823358376051137511) (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (404853563576578453027784833142055717453513095947577791596554599427081520650923442823358376051137511 : Int) * 1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 = (404853563576578453027784833142055717453513095947577791596554599427081520650923442823358376051137511 : Int) * 1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH2)) = q11EdgeS001G030082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 1 4 q11EdgeS001G030082F01LogH2 q11EdgeS001G030082F01LogH1 q11EdgeS001G030082F01LogH2_exact hBridge32
theorem q11EdgeS001G030082F01LogH0_exact : hsum (q11EdgeS001G030082F01LogY ^ 2) 0 6 = q11EdgeS001G030082F01LogH0 := by
  have hBridge1 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt2 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge6 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge8 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F01LogH0 = N3.frac (1397097860621582831934082026163492060017337386415202729477735267541966603760251178156127801657840314641664299081295163923868) (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F01LogH1 = N3.frac (404853563576578453027784833142055717453513095947577791596554599427081520650923442823358376051137511) (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213) := rfl
  have hInt19 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (723909365817371184025 : Int) * (404853563576578453027784833142055717453513095947577791596554599427081520650923442823358376051137511 : Int) * (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 : Int) = (293077286457623673421354589826119844504651225104093969533279265107158475461917585342513952344767987875509986314161461775 : Int) * 1150483768381552459172761 * 1214102120971324784755404506447124942017541287157700763103042485531239214332338406518214438268424213 := rfl
  have hBridge23 : ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH1) = N3.frac (293077286457623673421354589826119844504651225104093969533279265107158475461917585342513952344767987875509986314161461775) (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 + (293077286457623673421354589826119844504651225104093969533279265107158475461917585342513952344767987875509986314161461775 : Int) * 1) * (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 : Int) = (1397097860621582831934082026163492060017337386415202729477735267541966603760251178156127801657840314641664299081295163923868 : Int) * 1 * 1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH1)) = N3.frac (1397097860621582831934082026163492060017337386415202729477735267541966603760251178156127801657840314641664299081295163923868) (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1397097860621582831934082026163492060017337386415202729477735267541966603760251178156127801657840314641664299081295163923868 : Int) * 1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 = (1397097860621582831934082026163492060017337386415202729477735267541966603760251178156127801657840314641664299081295163923868 : Int) * 1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F01LogY ^ 2) * q11EdgeS001G030082F01LogH1)) = q11EdgeS001G030082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 0 5 q11EdgeS001G030082F01LogH1 q11EdgeS001G030082F01LogH0 q11EdgeS001G030082F01LogH1_exact hBridge32
theorem q11EdgeS001G030082F01LogP0_exact : (q11EdgeS001G030082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F01LogP0 := by
  have hBridge1 : q11EdgeS001G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082F01LogP1_exact : (q11EdgeS001G030082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F01LogP1 := by
  have hBridge1 : q11EdgeS001G030082F01LogP1 = N3.frac (723909365817371184025) (1150483768381552459172761) := rfl
  have hBridge2 : q11EdgeS001G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt4 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge8 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge10 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (723909365817371184025 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1 * 1150483768381552459172761 := rfl
  have hBridge15 : (q11EdgeS001G030082F01LogP0 * (q11EdgeS001G030082F01LogY ^ 2)) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (723909365817371184025 : Int) * 1150483768381552459172761 = (723909365817371184025 : Int) * 1150483768381552459172761 := rfl
  have hBridge19 : (q11EdgeS001G030082F01LogP0 * (q11EdgeS001G030082F01LogY ^ 2)) = q11EdgeS001G030082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 0 q11EdgeS001G030082F01LogP0 q11EdgeS001G030082F01LogP1 q11EdgeS001G030082F01LogP0_exact hBridge19
theorem q11EdgeS001G030082F01LogP2_exact : (q11EdgeS001G030082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F01LogP2 := by
  have hBridge1 : q11EdgeS001G030082F01LogP2 = N3.frac (524044769918108535261767440724430415200625) (1323612901309417645983070755587677449768444363121) := rfl
  have hBridge2 : q11EdgeS001G030082F01LogP1 = N3.frac (723909365817371184025) (1150483768381552459172761) := rfl
  have hBridge3 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt4 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge8 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge10 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge9.trans hBridge8
  have hInt11 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1323612901309417645983070755587677449768444363121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (723909365817371184025 : Int) * (723909365817371184025 : Int) * (1323612901309417645983070755587677449768444363121 : Int) = (524044769918108535261767440724430415200625 : Int) * 1150483768381552459172761 * 1150483768381552459172761 := rfl
  have hBridge15 : (q11EdgeS001G030082F01LogP1 * (q11EdgeS001G030082F01LogY ^ 2)) = N3.frac (524044769918108535261767440724430415200625) (1323612901309417645983070755587677449768444363121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1323612901309417645983070755587677449768444363121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1323612901309417645983070755587677449768444363121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (524044769918108535261767440724430415200625 : Int) * 1323612901309417645983070755587677449768444363121 = (524044769918108535261767440724430415200625 : Int) * 1323612901309417645983070755587677449768444363121 := rfl
  have hBridge19 : (q11EdgeS001G030082F01LogP1 * (q11EdgeS001G030082F01LogY ^ 2)) = q11EdgeS001G030082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 1 q11EdgeS001G030082F01LogP1 q11EdgeS001G030082F01LogP2 q11EdgeS001G030082F01LogP1_exact hBridge19
theorem q11EdgeS001G030082F01LogP3_exact : (q11EdgeS001G030082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F01LogP3 := by
  have hBridge1 : q11EdgeS001G030082F01LogP3 = N3.frac (379360917051328145832499252547866878193692483569382214170015625) (1522795158576898704723694618225066627881378206245889991180952681156147081) := rfl
  have hBridge2 : q11EdgeS001G030082F01LogP2 = N3.frac (524044769918108535261767440724430415200625) (1323612901309417645983070755587677449768444363121) := rfl
  have hBridge3 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt4 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge8 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge10 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge9.trans hBridge8
  have hInt11 : (1323612901309417645983070755587677449768444363121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1522795158576898704723694618225066627881378206245889991180952681156147081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (524044769918108535261767440724430415200625 : Int) * (723909365817371184025 : Int) * (1522795158576898704723694618225066627881378206245889991180952681156147081 : Int) = (379360917051328145832499252547866878193692483569382214170015625 : Int) * 1323612901309417645983070755587677449768444363121 * 1150483768381552459172761 := rfl
  have hBridge15 : (q11EdgeS001G030082F01LogP2 * (q11EdgeS001G030082F01LogY ^ 2)) = N3.frac (379360917051328145832499252547866878193692483569382214170015625) (1522795158576898704723694618225066627881378206245889991180952681156147081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1522795158576898704723694618225066627881378206245889991180952681156147081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1522795158576898704723694618225066627881378206245889991180952681156147081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (379360917051328145832499252547866878193692483569382214170015625 : Int) * 1522795158576898704723694618225066627881378206245889991180952681156147081 = (379360917051328145832499252547866878193692483569382214170015625 : Int) * 1522795158576898704723694618225066627881378206245889991180952681156147081 := rfl
  have hBridge19 : (q11EdgeS001G030082F01LogP2 * (q11EdgeS001G030082F01LogY ^ 2)) = q11EdgeS001G030082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 2 q11EdgeS001G030082F01LogP2 q11EdgeS001G030082F01LogP3 q11EdgeS001G030082F01LogP2_exact hBridge19
theorem q11EdgeS001G030082F01LogP4_exact : (q11EdgeS001G030082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F01LogP4 := by
  have hBridge1 : q11EdgeS001G030082F01LogP4 = N3.frac (274622920878523312399285828532818727277705721003243290683958811767749929059000390625) (1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641) := rfl
  have hBridge2 : q11EdgeS001G030082F01LogP3 = N3.frac (379360917051328145832499252547866878193692483569382214170015625) (1522795158576898704723694618225066627881378206245889991180952681156147081) := rfl
  have hBridge3 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt4 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge8 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge10 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge9.trans hBridge8
  have hInt11 : (1522795158576898704723694618225066627881378206245889991180952681156147081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (379360917051328145832499252547866878193692483569382214170015625 : Int) * (723909365817371184025 : Int) * (1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641 : Int) = (274622920878523312399285828532818727277705721003243290683958811767749929059000390625 : Int) * 1522795158576898704723694618225066627881378206245889991180952681156147081 * 1150483768381552459172761 := rfl
  have hBridge15 : (q11EdgeS001G030082F01LogP3 * (q11EdgeS001G030082F01LogY ^ 2)) = N3.frac (274622920878523312399285828532818727277705721003243290683958811767749929059000390625) (1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274622920878523312399285828532818727277705721003243290683958811767749929059000390625 : Int) * 1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641 = (274622920878523312399285828532818727277705721003243290683958811767749929059000390625 : Int) * 1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641 := rfl
  have hBridge19 : (q11EdgeS001G030082F01LogP3 * (q11EdgeS001G030082F01LogY ^ 2)) = q11EdgeS001G030082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 3 q11EdgeS001G030082F01LogP3 q11EdgeS001G030082F01LogP4 q11EdgeS001G030082F01LogP3_exact hBridge19
theorem q11EdgeS001G030082F01LogP5_exact : (q11EdgeS001G030082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F01LogP5 := by
  have hBridge1 : q11EdgeS001G030082F01LogP5 = N3.frac (198802104492085915215546123636060907755985298833996903661472318484431044672833883137160606493093759765625) (2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801) := rfl
  have hBridge2 : q11EdgeS001G030082F01LogP4 = N3.frac (274622920878523312399285828532818727277705721003243290683958811767749929059000390625) (1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641) := rfl
  have hBridge3 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt4 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge8 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge10 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge9.trans hBridge8
  have hInt11 : (1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274622920878523312399285828532818727277705721003243290683958811767749929059000390625 : Int) * (723909365817371184025 : Int) * (2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801 : Int) = (198802104492085915215546123636060907755985298833996903661472318484431044672833883137160606493093759765625 : Int) * 1751951112512734177136225839029040320371632449001011202168892475514053700335264655870439304860641 * 1150483768381552459172761 := rfl
  have hBridge15 : (q11EdgeS001G030082F01LogP4 * (q11EdgeS001G030082F01LogY ^ 2)) = N3.frac (198802104492085915215546123636060907755985298833996903661472318484431044672833883137160606493093759765625) (2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198802104492085915215546123636060907755985298833996903661472318484431044672833883137160606493093759765625 : Int) * 2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801 = (198802104492085915215546123636060907755985298833996903661472318484431044672833883137160606493093759765625 : Int) * 2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801 := rfl
  have hBridge19 : (q11EdgeS001G030082F01LogP4 * (q11EdgeS001G030082F01LogY ^ 2)) = q11EdgeS001G030082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 4 q11EdgeS001G030082F01LogP4 q11EdgeS001G030082F01LogP5 q11EdgeS001G030082F01LogP4_exact hBridge19
theorem q11EdgeS001G030082F01LogP6_exact : (q11EdgeS001G030082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F01LogP6 := by
  have hBridge1 : q11EdgeS001G030082F01LogP6 = N3.frac (143914705386024673944487868251349040998365034987779948429980102108103726669779105605008042361389826923243291983092812744140625) (2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561) := rfl
  have hBridge2 : q11EdgeS001G030082F01LogP5 = N3.frac (198802104492085915215546123636060907755985298833996903661472318484431044672833883137160606493093759765625) (2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801) := rfl
  have hBridge3 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hInt4 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge8 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge10 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge9.trans hBridge8
  have hInt11 : (2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198802104492085915215546123636060907755985298833996903661472318484431044672833883137160606493093759765625 : Int) * (723909365817371184025 : Int) * (2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561 : Int) = (143914705386024673944487868251349040998365034987779948429980102108103726669779105605008042361389826923243291983092812744140625 : Int) * 2015591317943903619423752772833572785242182879062191393229728698812206991752942655946299116458146531967949190613248199801 * 1150483768381552459172761 := rfl
  have hBridge15 : (q11EdgeS001G030082F01LogP5 * (q11EdgeS001G030082F01LogY ^ 2)) = N3.frac (143914705386024673944487868251349040998365034987779948429980102108103726669779105605008042361389826923243291983092812744140625) (2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143914705386024673944487868251349040998365034987779948429980102108103726669779105605008042361389826923243291983092812744140625 : Int) * 2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561 = (143914705386024673944487868251349040998365034987779948429980102108103726669779105605008042361389826923243291983092812744140625 : Int) * 2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561 := rfl
  have hBridge19 : (q11EdgeS001G030082F01LogP5 * (q11EdgeS001G030082F01LogY ^ 2)) = q11EdgeS001G030082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01LogY ^ 2) 5 q11EdgeS001G030082F01LogP5 q11EdgeS001G030082F01LogP6 q11EdgeS001G030082F01LogP5_exact hBridge19
def q11EdgeS001G030082F01LogPositive : QI := ⟨((2993321023549 : Rat) / 1099511627776), ((2993321023551 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082F01LogPositive_exact : logPos q11EdgeS001G030082F01LogArgument q11EdgeS001G030082F01LogK = q11EdgeS001G030082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082F01LogArgument q11EdgeS001G030082F01LogK q11EdgeS001G030082F01LogDown q11EdgeS001G030082F01LogUp q11EdgeS001G030082F01LogY q11EdgeS001G030082F01LogH0 q11EdgeS001G030082F01LogP6 q11EdgeS001G030082F01LogPositive
    q11EdgeS001G030082F01LogDown_exact q11EdgeS001G030082F01LogUp_exact q11EdgeS001G030082F01LogY_exact q11EdgeS001G030082F01LogH0_exact q11EdgeS001G030082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F01LogDown = N3.frac (522850250043) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G030082F01LogUp = N3.frac (1045700500087) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082F01LogY = N3.frac (-26905563845) (1072606063931) := rfl
  have hBridge7 : q11EdgeS001G030082F01LogH0 = N3.frac (1397097860621582831934082026163492060017337386415202729477735267541966603760251178156127801657840314641664299081295163923868) (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093) := rfl
  have hBridge8 : q11EdgeS001G030082F01LogP6 = N3.frac (143914705386024673944487868251349040998365034987779948429980102108103726669779105605008042361389826923243291983092812744140625) (2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (522850250043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522850250042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1072606063931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072606063930 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26905563845 : Int) * 1 < (0 : Int) * 1072606063931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26905563844 rfl
  have hBridge16 : q11EdgeS001G030082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082F01LogY) = N3.frac (26905563845) (1072606063931) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26905563845) (1072606063931))
  have hInt18 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26905563845 : Int) * (1397097860621582831934082026163492060017337386415202729477735267541966603760251178156127801657840314641664299081295163923868 : Int) * (1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 : Int) = (-37589705686666908269558348786408796028947042857099672716581469746858538674329255147116165945484519430406187095988961878243371193352460 : Int) * 1072606063931 * 1396804783335125208260660671573665940172832735190098635508201988276859445284789260570785287705495546653788789094981002462093 := rfl
  have hBridge22 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0) = N3.frac (-37589705686666908269558348786408796028947042857099672716581469746858538674329255147116165945484519430406187095988961878243371193352460) (1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37589705686666908269558348786408796028947042857099672716581469746858538674329255147116165945484519430406187095988961878243371193352460 : Int) * (1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 : Int) = (-75179411373333816539116697572817592057894085714199345433162939493717077348658510294232331890969038860812374191977923756486742386704920 : Int) * 1 * 1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) = N3.frac (-75179411373333816539116697572817592057894085714199345433162939493717077348658510294232331890969038860812374191977923756486742386704920) (1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2487271666561662186187999983860021369118992324529929716876027081335970997356013128540603992185776750587711412663948599254216050888397147872616682490049285291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26905563845 : Int) * (143914705386024673944487868251349040998365034987779948429980102108103726669779105605008042361389826923243291983092812744140625 : Int) * (2487271666561662186187999983860021369118992324529929716876027081335970997356013128540603992185776750587711412663948599254216050888397147872616682490049285291 : Int) = (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125 : Int) * 1072606063931 * 2318905094985242072752239900519456621545666398000692916405211459412307208488299508556849496122370762412690401562398995501130768898930232904820561 := rfl
  have hBridge32 : ((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) = N3.frac (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125) (2487271666561662186187999983860021369118992324529929716876027081335970997356013128540603992185776750587711412663948599254216050888397147872616682490049285291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1072606063931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26905563845 : Int) * (-26905563845 : Int) * (1150483768381552459172761 : Int) = (723909365817371184025 : Int) * 1072606063931 * 1072606063931 := rfl
  have hBridge37 : (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) = N3.frac (723909365817371184025) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082F01LogY ^ 2) = (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogY) := pow_two q11EdgeS001G030082F01LogY
  have hBridge39 : (q11EdgeS001G030082F01LogY ^ 2) = N3.frac (723909365817371184025) (1150483768381552459172761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1150483768381552459172761 - (723909365817371184025 : Int) * 1) * (1150483768381552459172761 : Int) = (1149759859015735087988736 : Int) * 1 * 1150483768381552459172761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2)) = N3.frac (1149759859015735087988736) (1150483768381552459172761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2487271666561662186187999983860021369118992324529929716876027081335970997356013128540603992185776750587711412663948599254216050888397147872616682490049285291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1150483768381552459172761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2485706621226612294465119054183962563359103703622959680026974444882937596887561807242506738416777768327022894694794695865700160918213823748853983557258838016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1149759859015735087988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125 : Int) * 1150483768381552459172761 * (2485706621226612294465119054183962563359103703622959680026974444882937596887561807242506738416777768327022894694794695865700160918213823748853983557258838016 : Int) = (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125 : Int) * 2487271666561662186187999983860021369118992324529929716876027081335970997356013128540603992185776750587711412663948599254216050888397147872616682490049285291 * (1149759859015735087988736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))) = N3.frac (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125) (2485706621226612294465119054183962563359103703622959680026974444882937596887561807242506738416777768327022894694794695865700160918213823748853983557258838016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2485706621226612294465119054183962563359103703622959680026974444882937596887561807242506738416777768327022894694794695865700160918213823748853983557258838016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1242853310613306147232559527091981281679551851811479840013487222441468798443780903621253369208388884163511447347397347932850080459106911874426991778629419008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125 : Int) * (1242853310613306147232559527091981281679551851811479840013487222441468798443780903621253369208388884163511447347397347932850080459106911874426991778629419008 : Int) = (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125 : Int) * 1 * 2485706621226612294465119054183962563359103703622959680026974444882937596887561807242506738416777768327022894694794695865700160918213823748853983557258838016 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2)))) = N3.frac (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125) (1242853310613306147232559527091981281679551851811479840013487222441468798443780903621253369208388884163511447347397347932850080459106911874426991778629419008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G030082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G030082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G030082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1045700500087 : Int) * 549755813888 - (522850250043 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G030082F01LogUp - q11EdgeS001G030082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045700500086 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (522850250043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1045700500086 : Int) = (1 : Int) * 1099511627776 * (522850250043 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082F01LogUp - q11EdgeS001G030082F01LogDown) / q11EdgeS001G030082F01LogDown) = N3.frac (1) (1045700500086) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1242853310613306147232559527091981281679551851811479840013487222441468798443780903621253369208388884163511447347397347932850080459106911874426991778629419008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-75179411373333816539116697572817592057894085714199345433162939493717077348658510294232331890969038860812374191977923756486742386704920 : Int) * 1242853310613306147232559527091981281679551851811479840013487222441468798443780903621253369208388884163511447347397347932850080459106911874426991778629419008 - (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125 : Int) * 1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583) * (8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056 : Int) = (-436556916270152726879869742809390514367521612382576587776283118829235169939635606226117829441174851598088128152258979732469565256384786695024339073357375315 : Int) * 1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 * 1242853310613306147232559527091981281679551851811479840013487222441468798443780903621253369208388884163511447347397347932850080459106911874426991778629419008 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))))) = N3.frac (-436556916270152726879869742809390514367521612382576587776283118829235169939635606226117829441174851598088128152258979732469565256384786695024339073357375315) (8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-436556916270152726879869742809390514367521612382576587776283118829235169939635606226117829441174851598088128152258979732469565256384786695024339073357375315 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056) * (4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 : Int) = (11293835921556304119673920233813517135718580963249386058640764061899408756203281439284923958337157085610743860269373778770330486797828364955049048991026748755861927876080529 : Int) * 8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))))) + ((q11EdgeS001G030082F01LogK : Rat) * L2.lo)) = N3.frac (11293835921556304119673920233813517135718580963249386058640764061899408756203281439284923958337157085610743860269373778770330486797828364955049048991026748755861927876080529) (4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1242853310613306147232559527091981281679551851811479840013487222441468798443780903621253369208388884163511447347397347932850080459106911874426991778629419008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (87878516912051949804322390804483524967241040027074332122165763202932137263701680054028016004633557466106870014462438742726773365795438213343322651014201344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-75179411373333816539116697572817592057894085714199345433162939493717077348658510294232331890969038860812374191977923756486742386704920 : Int) * 1242853310613306147232559527091981281679551851811479840013487222441468798443780903621253369208388884163511447347397347932850080459106911874426991778629419008 + (3872106293998052235558726325064620129961032989479372197293637149349203909796170957902541235492838551216822306919080333848105235595703125 : Int) * 1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583) * (87878516912051949804322390804483524967241040027074332122165763202932137263701680054028016004633557466106870014462438742726773365795438213343322651014201344 : Int) = (-4409665820910633604299598532256745283532317614461332383402309666429534941187118041769989643475034931186389402579386262782162151106239010314655209848661935 : Int) * 1498221280733081912529523889606240923801058649950680530476106368512550414697037866125649941855514984614169571039382268758086192762067583 * 1242853310613306147232559527091981281679551851811479840013487222441468798443780903621253369208388884163511447347397347932850080459106911874426991778629419008 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))))) = N3.frac (-4409665820910633604299598532256745283532317614461332383402309666429534941187118041769989643475034931186389402579386262782162151106239010314655209848661935) (87878516912051949804322390804483524967241040027074332122165763202932137263701680054028016004633557466106870014462438742726773365795438213343322651014201344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (87878516912051949804322390804483524967241040027074332122165763202932137263701680054028016004633557466106870014462438742726773365795438213343322651014201344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045700500086 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4409665820910633604299598532256745283532317614461332383402309666429534941187118041769989643475034931186389402579386262782162151106239010314655209848661935 : Int) * 1045700500086 + (1 : Int) * 87878516912051949804322390804483524967241040027074332122165763202932137263701680054028016004633557466106870014462438742726773365795438213343322651014201344) * (8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056 : Int) = (-436556916261832970668349778126657782758996227236636916171983617925096005190061279981952187138021776681818626438511335064080523330610009194048181746473834669 : Int) * 87878516912051949804322390804483524967241040027074332122165763202932137263701680054028016004633557466106870014462438742726773365795438213343322651014201344 * 1045700500086 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))))) + ((q11EdgeS001G030082F01LogUp - q11EdgeS001G030082F01LogDown) / q11EdgeS001G030082F01LogDown)) = N3.frac (-436556916261832970668349778126657782758996227236636916171983617925096005190061279981952187138021776681818626438511335064080523330610009194048181746473834669) (8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-436556916261832970668349778126657782758996227236636916171983617925096005190061279981952187138021776681818626438511335064080523330610009194048181746473834669 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056) * (4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 : Int) = (11293835921560271288599358093053050228089108732292600450106583875034012542800510428157703217379696176824763919879541536484109632253904940827039233574566012566250471848954991 : Int) * 8699973174293143030627916689643868971756862962680358880094410557090281589106466325348773584458722189144580131431781435529950563213748383120988942450405933056 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))))) + ((q11EdgeS001G030082F01LogUp - q11EdgeS001G030082F01LogDown) / q11EdgeS001G030082F01LogDown)) + ((q11EdgeS001G030082F01LogK : Rat) * L2.hi)) = N3.frac (11293835921560271288599358093053050228089108732292600450106583875034012542800510428157703217379696176824763919879541536484109632253904940827039233574566012566250471848954991) (4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993321023549 : Int) * 4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 ≤ (11293835921556304119673920233813517135718580963249386058640764061899408756203281439284923958337157085610743860269373778770330486797828364955049048991026748755861927876080529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1481635348093751426343547994171808741000300047276283498063362553968975011630918652319184835436866663714227808575278200434978843092823444480954302649259140934812855649173504 rfl
  have hInt115 : (11293835921556304119673920233813517135718580963249386058640764061899408756203281439284923958337157085610743860269373778770330486797828364955049048991026748755861927876080529 : Int) * 1099511627776 < ((2993321023549 : Int)+1) * 4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2666835136779611606296869433675037349200535639731791682035366845278328755147295957470078691698373027612190177069911769357363611442540889206345875139668859065187144350826495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))))) + ((q11EdgeS001G030082F01LogK : Rat) * L2.lo))) = N3.frac (2993321023549) 1099511627776 := root129_rdn_cert (2993321023549 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993321023551 : Int)-1) * 4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 < (11293835921560271288599358093053050228089108732292600450106583875034012542800510428157703217379696176824763919879541536484109632253904940827039233574566012566250471848954991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1695113226090933779698922448862916519713902008201033723904987549054248891376818529523244717140562707079913107239376755615666236073753566935610732229327343572566558969430015 rfl
  have hInt119 : (11293835921560271288599358093053050228089108732292600450106583875034012542800510428157703217379696176824763919879541536484109632253904940827039233574566012566250471848954991 : Int) * 1099511627776 ≤ (2993321023551 : Int) * 4148470484873363032640417427846846090200835687008075180098729399247303766778214609789263527135239691326417985645189969792342454535364333687300177788928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2453357258782429252941494978983929570486933678807041456193741850193054875401396080266018809994676984246504878405813214176676218461610766751689445559600656427433441030569984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))))) + ((q11EdgeS001G030082F01LogUp - q11EdgeS001G030082F01LogDown) / q11EdgeS001G030082F01LogDown)) + ((q11EdgeS001G030082F01LogK : Rat) * L2.hi))) = N3.frac (2993321023551) 1099511627776 := root129_rup_cert (2993321023551 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082F01LogPositive.lo = N3.frac (2993321023549) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G030082F01LogPositive.hi = N3.frac (2993321023551) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993321023549 : Int) * 1099511627776 = (2993321023549 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))))) + ((q11EdgeS001G030082F01LogK : Rat) * L2.lo))) = q11EdgeS001G030082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993321023551 : Int) * 1099511627776 = (2993321023551 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082F01LogY * q11EdgeS001G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F01LogY) * q11EdgeS001G030082F01LogP6) / ((1 : Rat) - (q11EdgeS001G030082F01LogY ^ 2))))) + ((q11EdgeS001G030082F01LogUp - q11EdgeS001G030082F01LogDown) / q11EdgeS001G030082F01LogDown)) + ((q11EdgeS001G030082F01LogK : Rat) * L2.hi))) = q11EdgeS001G030082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082F01LogValue : QI := ⟨((2993321023549 : Rat) / 1099511627776), ((2993321023551 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082F01LogValue_exact : logI q11EdgeS001G030082F01LogArgument = q11EdgeS001G030082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082F01LogArgument q11EdgeS001G030082F01LogK q11EdgeS001G030082F01LogPositive q11EdgeS001G030082F01LogValue q11EdgeS001G030082F01LogK_exact q11EdgeS001G030082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F01LogArgument = N3.frac (612249364546855066218840256408674733117721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (612249364546855066218840256408674733117721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612249364546855066218840256408674733117720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F01LogPositive.lo = N3.frac (2993321023549) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G030082F01LogPositive.hi = N3.frac (2993321023551) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082F01LogValue.lo = N3.frac (2993321023549) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G030082F01LogValue.hi = N3.frac (2993321023551) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2993321023549 : Int) * 1099511627776 = (2993321023549 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G030082F01LogPositive.lo = q11EdgeS001G030082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2993321023551 : Int) * 1099511627776 = (2993321023551 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082F01LogPositive.hi = q11EdgeS001G030082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082F01AtanMagnitude : Rat := ((41161624691251149319 : Rat) / 1304711470000000000)
def q11EdgeS001G030082F01AtanReduced : Rat := ((1304711470000000000 : Rat) / 41161624691251149319)
def q11EdgeS001G030082F01AtanRatio : Rat := ((1304711470000000000 : Rat) / 41161624691251149319)
def q11EdgeS001G030082F01AtanDown : Rat := ((4356440747 : Rat) / 137438953472)
def q11EdgeS001G030082F01AtanUp : Rat := ((34851525977 : Rat) / 1099511627776)
def q11EdgeS001G030082F01AtanIndex : Nat := 0
theorem q11EdgeS001G030082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082F01AtanArgument = q11EdgeS001G030082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082F01AtanArgument = N3.frac (41161624691251149319) (1304711470000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1304711470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304711469999999999 rfl
  have hInt5 : (0 : Int) * 1304711470000000000 ≤ (41161624691251149319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41161624691251149319 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082F01AtanMagnitude = N3.frac (41161624691251149319) (1304711470000000000) := rfl
  have hInt8 : (1304711470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1304711470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41161624691251149319 : Int) * 1304711470000000000 = (41161624691251149319 : Int) * 1304711470000000000 := rfl
  have hBridge11 : q11EdgeS001G030082F01AtanArgument = q11EdgeS001G030082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082F01AtanMagnitude = q11EdgeS001G030082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G030082F01AtanMagnitude = N3.frac (41161624691251149319) (1304711470000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1304711470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304711469999999999 rfl
  have hInt5 : (1 : Int) * 1304711470000000000 < (41161624691251149319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39856913221251149318 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1304711470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1304711470000000000 * (41161624691251149319 : Int) = (1304711470000000000 : Int) * 1 * (41161624691251149319 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082F01AtanMagnitude) = N3.frac (1304711470000000000) (41161624691251149319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082F01AtanReduced = N3.frac (1304711470000000000) (41161624691251149319) := rfl
  have hInt14 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1304711470000000000 : Int) * 41161624691251149319 = (1304711470000000000 : Int) * 41161624691251149319 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082F01AtanMagnitude) = q11EdgeS001G030082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082F01AtanIndex_exact : atIdx q11EdgeS001G030082F01AtanReduced = q11EdgeS001G030082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G030082F01AtanReduced = N3.frac (1304711470000000000) (41161624691251149319) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (41161624691251149319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41161624691251149318 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1304711470000000000 : Int) * 8 < (1 : Int) * 41161624691251149319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30723932931251149318 rfl
  have hBridge13 : q11EdgeS001G030082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082F01AtanIndex]
theorem q11EdgeS001G030082F01AtanRatio_exact : (q11EdgeS001G030082F01AtanReduced - (q11EdgeS001G030082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082F01AtanReduced * ((q11EdgeS001G030082F01AtanIndex : Rat) / 4)) = q11EdgeS001G030082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G030082F01AtanReduced = N3.frac (1304711470000000000) (41161624691251149319) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1304711470000000000 : Int) * 1 - (0 : Int) * 41161624691251149319) * (41161624691251149319 : Int) = (1304711470000000000 : Int) * 41161624691251149319 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082F01AtanReduced - ((q11EdgeS001G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1304711470000000000) (41161624691251149319) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1304711470000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 41161624691251149319 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082F01AtanReduced * ((q11EdgeS001G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082F01AtanReduced * ((q11EdgeS001G030082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1304711470000000000 : Int) * 1 * (41161624691251149319 : Int) = (1304711470000000000 : Int) * 41161624691251149319 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F01AtanReduced - ((q11EdgeS001G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F01AtanReduced * ((q11EdgeS001G030082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1304711470000000000) (41161624691251149319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082F01AtanRatio = N3.frac (1304711470000000000) (41161624691251149319) := rfl
  have hInt35 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (41161624691251149319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1304711470000000000 : Int) * 41161624691251149319 = (1304711470000000000 : Int) * 41161624691251149319 := rfl
  have hBridge38 : ((q11EdgeS001G030082F01AtanReduced - ((q11EdgeS001G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F01AtanReduced * ((q11EdgeS001G030082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082F01AtanDown_exact : rdn q11EdgeS001G030082F01AtanRatio = q11EdgeS001G030082F01AtanDown := by
  have hBridge1 : q11EdgeS001G030082F01AtanRatio = N3.frac (1304711470000000000) (41161624691251149319) := rfl
  have hInt2 : 0 < (41161624691251149319 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34851525976 : Int) * 41161624691251149319 ≤ (1304711470000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16215380289016789656 rfl
  have hInt4 : (1304711470000000000 : Int) * 1099511627776 < ((34851525976 : Int)+1) * 41161624691251149319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24946244402234359662 rfl
  have hBridge5 : (rdn q11EdgeS001G030082F01AtanRatio) = N3.frac (34851525976) 1099511627776 := root129_rdn_cert (34851525976 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34851525976 : Int) * 137438953472 = (4356440747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082F01AtanRatio) = q11EdgeS001G030082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082F01AtanUp_exact : rup q11EdgeS001G030082F01AtanRatio = q11EdgeS001G030082F01AtanUp := by
  have hBridge1 : q11EdgeS001G030082F01AtanRatio = N3.frac (1304711470000000000) (41161624691251149319) := rfl
  have hInt2 : 0 < (41161624691251149319 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34851525977 : Int)-1) * 41161624691251149319 < (1304711470000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16215380289016789655 rfl
  have hInt4 : (1304711470000000000 : Int) * 1099511627776 ≤ (34851525977 : Int) * 41161624691251149319 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24946244402234359663 rfl
  have hBridge5 : (rup q11EdgeS001G030082F01AtanRatio) = N3.frac (34851525977) 1099511627776 := root129_rup_cert (34851525977 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F01AtanUp = N3.frac (34851525977) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34851525977 : Int) * 1099511627776 = (34851525977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082F01AtanRatio) = q11EdgeS001G030082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082F01AtanH0 : Rat := ((8330215759864794262617816060605495999842154420508618536116883428634999098690454105251922528660541648161001115460797 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G030082F01AtanH1 : Rat := ((146959952771862616856620922481673796520918721986461565410334219759155829170860326670343439707 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G030082F01AtanH2 : Rat := ((4667461345179045704031471173074336075621722788688783540926367085723597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G030082F01AtanH3 : Rat := ((35296798958550269773593302462232033915017806735 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G030082F01AtanH4 : Rat := ((207613318062425292140543 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G030082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F01AtanP1 : Rat := ((18978575982121918009 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G030082F01AtanP2 : Rat := ((360186346309174924718776183676918524081 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G030082F01AtanP3 : Rat := ((6835823941151554774715422889218824426125063428253174074729 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G030082F01AtanP4 : Rat := ((129734204067552888914151276455689175896178648747026005028088213889999376894561 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G030082F01AtanP5 : Rat := ((2462170449376162898919941224975196176470875629739635024519033966714269468439916010076127480049049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G030082F01AtanP6 : Rat := ((46728488954420774995768067345861904185054390741305503993047396633101648794234873004409745880504770934138885276423441 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G030082F01AtanH6_exact : hsum (-q11EdgeS001G030082F01AtanDown ^ 2) 6 0 = q11EdgeS001G030082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge8 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (-18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082F01AtanH5_exact : hsum (-q11EdgeS001G030082F01AtanDown ^ 2) 5 1 = q11EdgeS001G030082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge8 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (-18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18978575982121918009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH6)) = q11EdgeS001G030082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F01AtanDown ^ 2) 5 0 q11EdgeS001G030082F01AtanH6 q11EdgeS001G030082F01AtanH5 q11EdgeS001G030082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_abc88b96c8a5f26b : q11EdgeS001G030082F01AtanH4 = N3.frac (207613318062425292140543) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanH4_exact : hsum (-q11EdgeS001G030082F01AtanDown ^ 2) 4 2 = q11EdgeS001G030082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge8 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (-18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F01AtanH4 = N3.frac (207613318062425292140543) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_abc88b96c8a5f26b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18978575982121918009 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-18978575982121918009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH5) = N3.frac (-18978575982121918009) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-18978575982121918009 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207613318062425292140543 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH5)) = N3.frac (207613318062425292140543) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207613318062425292140543 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207613318062425292140543 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH5)) = q11EdgeS001G030082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F01AtanDown ^ 2) 4 1 q11EdgeS001G030082F01AtanH5 q11EdgeS001G030082F01AtanH4 q11EdgeS001G030082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75ed64c3c0804c57 : q11EdgeS001G030082F01AtanH3 = N3.frac (35296798958550269773593302462232033915017806735) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanH3_exact : hsum (-q11EdgeS001G030082F01AtanDown ^ 2) 3 3 = q11EdgeS001G030082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge8 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (-18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F01AtanH3 = N3.frac (35296798958550269773593302462232033915017806735) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_75ed64c3c0804c57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F01AtanH4 = N3.frac (207613318062425292140543) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_abc88b96c8a5f26b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18978575982121918009 : Int) * (207613318062425292140543 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3940205131748183228467897377567244350738887 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH4) = N3.frac (-3940205131748183228467897377567244350738887) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3940205131748183228467897377567244350738887 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35296798958550269773593302462232033915017806735 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH4)) = N3.frac (35296798958550269773593302462232033915017806735) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35296798958550269773593302462232033915017806735 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35296798958550269773593302462232033915017806735 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH4)) = q11EdgeS001G030082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F01AtanDown ^ 2) 3 2 q11EdgeS001G030082F01AtanH4 q11EdgeS001G030082F01AtanH3 q11EdgeS001G030082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a49780393fc5153f : q11EdgeS001G030082F01AtanH2 = N3.frac (4667461345179045704031471173074336075621722788688783540926367085723597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanH2_exact : hsum (-q11EdgeS001G030082F01AtanDown ^ 2) 2 4 = q11EdgeS001G030082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge8 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (-18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F01AtanH2 = N3.frac (4667461345179045704031471173074336075621722788688783540926367085723597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a49780393fc5153f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F01AtanH3 = N3.frac (35296798958550269773593302462232033915017806735) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_75ed64c3c0804c57
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18978575982121918009 : Int) * (35296798958550269773593302462232033915017806735 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-669882980960528078917838150362987717182496503274128284966677990615 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH3) = N3.frac (-669882980960528078917838150362987717182496503274128284966677990615) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-669882980960528078917838150362987717182496503274128284966677990615 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667461345179045704031471173074336075621722788688783540926367085723597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH3)) = N3.frac (4667461345179045704031471173074336075621722788688783540926367085723597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667461345179045704031471173074336075621722788688783540926367085723597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667461345179045704031471173074336075621722788688783540926367085723597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH3)) = q11EdgeS001G030082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F01AtanDown ^ 2) 2 3 q11EdgeS001G030082F01AtanH3 q11EdgeS001G030082F01AtanH2 q11EdgeS001G030082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3acc47bc46c2c1de : q11EdgeS001G030082F01AtanH1 = N3.frac (146959952771862616856620922481673796520918721986461565410334219759155829170860326670343439707) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanH1_exact : hsum (-q11EdgeS001G030082F01AtanDown ^ 2) 1 5 = q11EdgeS001G030082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge8 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (-18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F01AtanH1 = N3.frac (146959952771862616856620922481673796520918721986461565410334219759155829170860326670343439707) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3acc47bc46c2c1de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F01AtanH2 = N3.frac (4667461345179045704031471173074336075621722788688783540926367085723597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a49780393fc5153f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18978575982121918009 : Int) * (4667461345179045704031471173074336075621722788688783540926367085723597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-88581769783097495882500650378189479984152681298207682462168928613570905805541807270558373 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH2) = N3.frac (-88581769783097495882500650378189479984152681298207682462168928613570905805541807270558373) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-88581769783097495882500650378189479984152681298207682462168928613570905805541807270558373 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146959952771862616856620922481673796520918721986461565410334219759155829170860326670343439707 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH2)) = N3.frac (146959952771862616856620922481673796520918721986461565410334219759155829170860326670343439707) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146959952771862616856620922481673796520918721986461565410334219759155829170860326670343439707 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146959952771862616856620922481673796520918721986461565410334219759155829170860326670343439707 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH2)) = q11EdgeS001G030082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F01AtanDown ^ 2) 1 4 q11EdgeS001G030082F01AtanH2 q11EdgeS001G030082F01AtanH1 q11EdgeS001G030082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8ecb2196b4951b42 : q11EdgeS001G030082F01AtanH0 = N3.frac (8330215759864794262617816060605495999842154420508618536116883428634999098690454105251922528660541648161001115460797) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanH0_exact : hsum (-q11EdgeS001G030082F01AtanDown ^ 2) 0 6 = q11EdgeS001G030082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge8 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (-18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F01AtanH0 = N3.frac (8330215759864794262617816060605495999842154420508618536116883428634999098690454105251922528660541648161001115460797) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8ecb2196b4951b42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F01AtanH1 = N3.frac (146959952771862616856620922481673796520918721986461565410334219759155829170860326670343439707) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3acc47bc46c2c1de
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18978575982121918009 : Int) * (146959952771862616856620922481673796520918721986461565410334219759155829170860326670343439707 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-2789090630009843250523413698558067211147372225925696331898104916723675860194989508235709448359273188789288983363 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH1) = N3.frac (-2789090630009843250523413698558067211147372225925696331898104916723675860194989508235709448359273188789288983363) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-2789090630009843250523413698558067211147372225925696331898104916723675860194989508235709448359273188789288983363 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8330215759864794262617816060605495999842154420508618536116883428634999098690454105251922528660541648161001115460797 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH1)) = N3.frac (8330215759864794262617816060605495999842154420508618536116883428634999098690454105251922528660541648161001115460797) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8330215759864794262617816060605495999842154420508618536116883428634999098690454105251922528660541648161001115460797 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8330215759864794262617816060605495999842154420508618536116883428634999098690454105251922528660541648161001115460797 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F01AtanDown ^ 2)) * q11EdgeS001G030082F01AtanH1)) = q11EdgeS001G030082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F01AtanDown ^ 2) 0 5 q11EdgeS001G030082F01AtanH1 q11EdgeS001G030082F01AtanH0 q11EdgeS001G030082F01AtanH1_exact hBridge33
theorem q11EdgeS001G030082F01AtanP0_exact : (q11EdgeS001G030082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_88b7db99bf76cf06 : q11EdgeS001G030082F01AtanP1 = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanP1_exact : (q11EdgeS001G030082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G030082F01AtanP1 = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_88b7db99bf76cf06
  have hBridge2 : q11EdgeS001G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge10 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18978575982121918009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F01AtanP0 * (q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18978575982121918009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (18978575982121918009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F01AtanP0 * (q11EdgeS001G030082F01AtanDown ^ 2)) = q11EdgeS001G030082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01AtanDown ^ 2) 0 q11EdgeS001G030082F01AtanP0 q11EdgeS001G030082F01AtanP1 q11EdgeS001G030082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36302246bcb3e4a0 : q11EdgeS001G030082F01AtanP2 = N3.frac (360186346309174924718776183676918524081) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanP2_exact : (q11EdgeS001G030082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G030082F01AtanP2 = N3.frac (360186346309174924718776183676918524081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_36302246bcb3e4a0
  have hBridge2 : q11EdgeS001G030082F01AtanP1 = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_88b7db99bf76cf06
  have hBridge3 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge10 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18978575982121918009 : Int) * (18978575982121918009 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (360186346309174924718776183676918524081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F01AtanP1 * (q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (360186346309174924718776183676918524081) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (360186346309174924718776183676918524081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (360186346309174924718776183676918524081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F01AtanP1 * (q11EdgeS001G030082F01AtanDown ^ 2)) = q11EdgeS001G030082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01AtanDown ^ 2) 1 q11EdgeS001G030082F01AtanP1 q11EdgeS001G030082F01AtanP2 q11EdgeS001G030082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4b1dae554e0e527f : q11EdgeS001G030082F01AtanP3 = N3.frac (6835823941151554774715422889218824426125063428253174074729) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanP3_exact : (q11EdgeS001G030082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G030082F01AtanP3 = N3.frac (6835823941151554774715422889218824426125063428253174074729) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4b1dae554e0e527f
  have hBridge2 : q11EdgeS001G030082F01AtanP2 = N3.frac (360186346309174924718776183676918524081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_36302246bcb3e4a0
  have hBridge3 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge10 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (360186346309174924718776183676918524081 : Int) * (18978575982121918009 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (6835823941151554774715422889218824426125063428253174074729 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F01AtanP2 * (q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (6835823941151554774715422889218824426125063428253174074729) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6835823941151554774715422889218824426125063428253174074729 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (6835823941151554774715422889218824426125063428253174074729 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F01AtanP2 * (q11EdgeS001G030082F01AtanDown ^ 2)) = q11EdgeS001G030082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01AtanDown ^ 2) 2 q11EdgeS001G030082F01AtanP2 q11EdgeS001G030082F01AtanP3 q11EdgeS001G030082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4dce8c3e7a34a065 : q11EdgeS001G030082F01AtanP4 = N3.frac (129734204067552888914151276455689175896178648747026005028088213889999376894561) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanP4_exact : (q11EdgeS001G030082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G030082F01AtanP4 = N3.frac (129734204067552888914151276455689175896178648747026005028088213889999376894561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4dce8c3e7a34a065
  have hBridge2 : q11EdgeS001G030082F01AtanP3 = N3.frac (6835823941151554774715422889218824426125063428253174074729) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4b1dae554e0e527f
  have hBridge3 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge10 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6835823941151554774715422889218824426125063428253174074729 : Int) * (18978575982121918009 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (129734204067552888914151276455689175896178648747026005028088213889999376894561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F01AtanP3 * (q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (129734204067552888914151276455689175896178648747026005028088213889999376894561) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129734204067552888914151276455689175896178648747026005028088213889999376894561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (129734204067552888914151276455689175896178648747026005028088213889999376894561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F01AtanP3 * (q11EdgeS001G030082F01AtanDown ^ 2)) = q11EdgeS001G030082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01AtanDown ^ 2) 3 q11EdgeS001G030082F01AtanP3 q11EdgeS001G030082F01AtanP4 q11EdgeS001G030082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_044b33af90481b23 : q11EdgeS001G030082F01AtanP5 = N3.frac (2462170449376162898919941224975196176470875629739635024519033966714269468439916010076127480049049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanP5_exact : (q11EdgeS001G030082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G030082F01AtanP5 = N3.frac (2462170449376162898919941224975196176470875629739635024519033966714269468439916010076127480049049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_044b33af90481b23
  have hBridge2 : q11EdgeS001G030082F01AtanP4 = N3.frac (129734204067552888914151276455689175896178648747026005028088213889999376894561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4dce8c3e7a34a065
  have hBridge3 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge10 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129734204067552888914151276455689175896178648747026005028088213889999376894561 : Int) * (18978575982121918009 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2462170449376162898919941224975196176470875629739635024519033966714269468439916010076127480049049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F01AtanP4 * (q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (2462170449376162898919941224975196176470875629739635024519033966714269468439916010076127480049049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2462170449376162898919941224975196176470875629739635024519033966714269468439916010076127480049049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2462170449376162898919941224975196176470875629739635024519033966714269468439916010076127480049049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F01AtanP4 * (q11EdgeS001G030082F01AtanDown ^ 2)) = q11EdgeS001G030082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01AtanDown ^ 2) 4 q11EdgeS001G030082F01AtanP4 q11EdgeS001G030082F01AtanP5 q11EdgeS001G030082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d8346226ecd9ceb0 : q11EdgeS001G030082F01AtanP6 = N3.frac (46728488954420774995768067345861904185054390741305503993047396633101648794234873004409745880504770934138885276423441) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanP6_exact : (q11EdgeS001G030082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G030082F01AtanP6 = N3.frac (46728488954420774995768067345861904185054390741305503993047396633101648794234873004409745880504770934138885276423441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d8346226ecd9ceb0
  have hBridge2 : q11EdgeS001G030082F01AtanP5 = N3.frac (2462170449376162898919941224975196176470875629739635024519033966714269468439916010076127480049049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_044b33af90481b23
  have hBridge3 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4356440747 : Int) * (4356440747 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (18978575982121918009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F01AtanDown ^ 2) = (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanDown) := pow_two q11EdgeS001G030082F01AtanDown
  have hBridge10 : (q11EdgeS001G030082F01AtanDown ^ 2) = N3.frac (18978575982121918009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2462170449376162898919941224975196176470875629739635024519033966714269468439916010076127480049049 : Int) * (18978575982121918009 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (46728488954420774995768067345861904185054390741305503993047396633101648794234873004409745880504770934138885276423441 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F01AtanP5 * (q11EdgeS001G030082F01AtanDown ^ 2)) = N3.frac (46728488954420774995768067345861904185054390741305503993047396633101648794234873004409745880504770934138885276423441) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46728488954420774995768067345861904185054390741305503993047396633101648794234873004409745880504770934138885276423441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (46728488954420774995768067345861904185054390741305503993047396633101648794234873004409745880504770934138885276423441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F01AtanP5 * (q11EdgeS001G030082F01AtanDown ^ 2)) = q11EdgeS001G030082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F01AtanDown ^ 2) 5 q11EdgeS001G030082F01AtanP5 q11EdgeS001G030082F01AtanP6 q11EdgeS001G030082F01AtanP5_exact hBridge19
def q11EdgeS001G030082F01AtanSeries : QI := ⟨((8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Rat) / (45045 * 2 ^ 481)), ((8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G030082F01AtanShifted : QI := ⟨((8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Rat) / (45045 * 2 ^ 481)), ((8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G030082F01AtanPositive : QI := ⟨((8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G030082F01AtanValue : QI := ⟨((1692268965149 : Rat) / 1099511627776), ((1692268965151 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3b3f50f5e9da7ea2 : q11EdgeS001G030082F01AtanSeries.lo = N3.frac (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77fdee7c16ce5463 : q11EdgeS001G030082F01AtanSeries.hi = N3.frac (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanSeries_exact : atser q11EdgeS001G030082F01AtanRatio = q11EdgeS001G030082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082F01AtanRatio q11EdgeS001G030082F01AtanDown q11EdgeS001G030082F01AtanUp q11EdgeS001G030082F01AtanH0 q11EdgeS001G030082F01AtanP6 q11EdgeS001G030082F01AtanSeries
    q11EdgeS001G030082F01AtanDown_exact q11EdgeS001G030082F01AtanUp_exact q11EdgeS001G030082F01AtanH0_exact q11EdgeS001G030082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F01AtanDown = N3.frac (4356440747) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G030082F01AtanUp = N3.frac (34851525977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082F01AtanH0 = N3.frac (8330215759864794262617816060605495999842154420508618536116883428634999098690454105251922528660541648161001115460797) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8ecb2196b4951b42
  have hBridge7 : q11EdgeS001G030082F01AtanP6 = N3.frac (46728488954420774995768067345861904185054390741305503993047396633101648794234873004409745880504770934138885276423441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d8346226ecd9ceb0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4356440747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4356440747 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4356440747 : Int) * (8330215759864794262617816060605495999842154420508618536116883428634999098690454105251922528660541648161001115460797 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (36290091367576556936440072774572804265857867085769918255419082123154576663843368604052902003944058967139122875705867731895359 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanH0) = N3.frac (36290091367576556936440072774572804265857867085769918255419082123154576663843368604052902003944058967139122875705867731895359) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4356440747 : Int) * (46728488954420774995768067345861904185054390741305503993047396633101648794234873004409745880504770934138885276423441 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (203569893326778089974882761146952941226780776236682833570682883394714631800088219444780927637746377025383893175369436798350427 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanP6) = N3.frac (203569893326778089974882761146952941226780776236682833570682883394714631800088219444780927637746377025383893175369436798350427) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (203569893326778089974882761146952941226780776236682833570682883394714631800088219444780927637746377025383893175369436798350427 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (203569893326778089974882761146952941226780776236682833570682883394714631800088219444780927637746377025383893175369436798350427 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanP6) / (13 : Rat)) = N3.frac (203569893326778089974882761146952941226780776236682833570682883394714631800088219444780927637746377025383893175369436798350427) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((36290091367576556936440072774572804265857867085769918255419082123154576663843368604052902003944058967139122875705867731895359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (203569893326778089974882761146952941226780776236682833570682883394714631800088219444780927637746377025383893175369436798350427 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanH0) - ((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanP6) / (13 : Rat))) = N3.frac (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((36290091367576556936440072774572804265857867085769918255419082123154576663843368604052902003944058967139122875705867731895359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (203569893326778089974882761146952941226780776236682833570682883394714631800088219444780927637746377025383893175369436798350427 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8911505778995070072722029238752798009154467025516818911646378337042779320835948692086076010066512910682792891174640006380283517154774090764897346483 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanH0) + ((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanP6) / (13 : Rat))) = N3.frac (8911505778995070072722029238752798009154467025516818911646378337042779320835948692086076010066512910682792891174640006380283517154774090764897346483) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34851525977 : Int) * 137438953472 - (4356440747 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G030082F01AtanUp - q11EdgeS001G030082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8911505778995070072722029238752798009154467025516818911646378337042779320835948692086076010066512910682792891174640006380283517154774090764897346483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanH0) + ((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F01AtanUp - q11EdgeS001G030082F01AtanDown)) = N3.frac (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082F01AtanSeries.lo = N3.frac (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b3f50f5e9da7ea2
  have hBridge52 : q11EdgeS001G030082F01AtanSeries.hi = N3.frac (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77fdee7c16ce5463
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanH0) - ((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanP6) / (13 : Rat))) = q11EdgeS001G030082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanH0) + ((q11EdgeS001G030082F01AtanDown * q11EdgeS001G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F01AtanUp - q11EdgeS001G030082F01AtanDown)) = q11EdgeS001G030082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b9ad029dbbb7825e : q11EdgeS001G030082F01AtanShifted.lo = N3.frac (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0f378f3656bba5a : q11EdgeS001G030082F01AtanShifted.hi = N3.frac (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanShifted_exact : atanS q11EdgeS001G030082F01AtanReduced = q11EdgeS001G030082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082F01AtanReduced q11EdgeS001G030082F01AtanRatio q11EdgeS001G030082F01AtanIndex q11EdgeS001G030082F01AtanSeries q11EdgeS001G030082F01AtanShifted
    q11EdgeS001G030082F01AtanIndex_exact q11EdgeS001G030082F01AtanRatio_exact q11EdgeS001G030082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F01AtanSeries.lo = N3.frac (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b3f50f5e9da7ea2
  have hBridge5 : q11EdgeS001G030082F01AtanSeries.hi = N3.frac (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77fdee7c16ce5463
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082F01AtanSeries.lo) = N3.frac (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082F01AtanSeries.hi) = N3.frac (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082F01AtanShifted.lo = N3.frac (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b9ad029dbbb7825e
  have hBridge17 : q11EdgeS001G030082F01AtanShifted.hi = N3.frac (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d0f378f3656bba5a
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082F01AtanSeries.lo) = q11EdgeS001G030082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082F01AtanSeries.hi) = q11EdgeS001G030082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_368897d874a5c6e3 : q11EdgeS001G030082F01AtanPositive.lo = N3.frac (8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3794224ec895da2f : q11EdgeS001G030082F01AtanPositive.hi = N3.frac (8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F01AtanPositive_exact : atanP q11EdgeS001G030082F01AtanMagnitude = q11EdgeS001G030082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082F01AtanMagnitude q11EdgeS001G030082F01AtanReduced q11EdgeS001G030082F01AtanShifted q11EdgeS001G030082F01AtanPositive
    q11EdgeS001G030082F01AtanReduced_exact q11EdgeS001G030082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F01AtanMagnitude = N3.frac (41161624691251149319) (1304711470000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1304711470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304711469999999999 rfl
  have hInt7 : (1 : Int) * 1304711470000000000 < (41161624691251149319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39856913221251149318 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082F01AtanShifted.lo = N3.frac (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b9ad029dbbb7825e
  have hBridge24 : q11EdgeS001G030082F01AtanShifted.hi = N3.frac (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d0f378f3656bba5a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8911505779250854840971213710509003407016304246219629654553880227866058430383541635313169833943296315990616952195613035956488673287712107408342246323 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F01AtanShifted.hi) = N3.frac (8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8911505778995070071311289877998225845628529490768435028944787557722567284191116310160703611691901549930461062645057613594373137449463893752328887373 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F01AtanShifted.lo) = N3.frac (8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082F01AtanPositive.lo = N3.frac (8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_368897d874a5c6e3
  have hBridge46 : q11EdgeS001G030082F01AtanPositive.hi = N3.frac (8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3794224ec895da2f
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F01AtanShifted.hi) = q11EdgeS001G030082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F01AtanShifted.lo) = q11EdgeS001G030082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082F01AtanValue_exact : atanI q11EdgeS001G030082F01AtanArgument = q11EdgeS001G030082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082F01AtanArgument q11EdgeS001G030082F01AtanMagnitude q11EdgeS001G030082F01AtanPositive q11EdgeS001G030082F01AtanValue
    q11EdgeS001G030082F01AtanMagnitude_exact q11EdgeS001G030082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F01AtanArgument = N3.frac (41161624691251149319) (1304711470000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1304711470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304711469999999999 rfl
  have hInt7 : (0 : Int) * 1304711470000000000 ≤ (41161624691251149319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41161624691251149319 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F01AtanPositive.lo = N3.frac (8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_368897d874a5c6e3
  have hBridge10 : q11EdgeS001G030082F01AtanPositive.hi = N3.frac (8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3794224ec895da2f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692268965149 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1993235626727816406753591014915567990469607754070942128638090993185044793773750781495871249181001344103490094875384841877978804137313768135293497393967892858404864 rfl
  have hInt13 : (8256084920235047215714678553369545268325475772823747989115912005575182101874746522269233111404916074241507146483701849382004606779688509002958481874737350788012889 : Int) * 1099511627776 < ((1692268965149 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3370959756305320726371105610451908520243801797028591924800123318274491566972111887812569470900137108079066214342593114067053470661023817757263302606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G030082F01AtanPositive.lo) = N3.frac (1692268965149) 1099511627776 := root129_rdn_cert (1692268965149 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692268965151 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1993235685803141112141658340691863497915876080144735381769474812377851923147405913266713958369123594512268388605298225380674386712371723951722203411404597911093247 rfl
  have hInt17 : (8256084920239925923048550689809834122199942005650200747676732560375347800900795803916261365379883233315209916214756258042341283891540884547301817972354221822944423 : Int) * 1099511627776 ≤ (1692268965151 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3370959697229996020983038284675613012797533470954798671668739499081684437598456756041726761712014857670287920612679730564357888085965861940834596588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G030082F01AtanPositive.hi) = N3.frac (1692268965151) 1099511627776 := root129_rup_cert (1692268965151 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082F01AtanValue.lo = N3.frac (1692268965149) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G030082F01AtanValue.hi = N3.frac (1692268965151) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692268965149 : Int) * 1099511627776 = (1692268965149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082F01AtanPositive.lo) = q11EdgeS001G030082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692268965151 : Int) * 1099511627776 = (1692268965151 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082F01AtanPositive.hi) = q11EdgeS001G030082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082F01 : EV := ⟨⟨((1757596505961 : Rat) / 1099511627776), ((878798252983 : Rat) / 549755813888)⟩, ⟨((2993321023549 : Rat) / 2199023255552), ((2993321023551 : Rat) / 2199023255552)⟩, ⟨((1692268965149 : Rat) / 1099511627776), ((1692268965151 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G030082F01AtU_exact : edge q11EdgeS001G030082F01U q11EdgeS001G030082Y = q11EdgeS001G030082F01 := by
  refine q11Edge082_exact q11EdgeS001G030082F01U q11EdgeS001G030082Y q11EdgeS001G030082F01LogArgument q11EdgeS001G030082F01AtanArgument q11EdgeS001G030082F01LogValue q11EdgeS001G030082F01AtanValue q11EdgeS001G030082F01
    q11EdgeS001G030082F01LogArgument_exact q11EdgeS001G030082F01AtanArgument_exact q11EdgeS001G030082F01LogValue_exact q11EdgeS001G030082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F01U = N3.frac (782070869133771837061) (200585915790318445000) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (200585915790318445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200585915790318444999 rfl
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (782070869133771837061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782070869133771837061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082F01LogValue.lo = N3.frac (2993321023549) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G030082F01LogValue.hi = N3.frac (2993321023551) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2993321023549 : Int) * (2199023255552 : Int) = (2993321023549 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.lo) = N3.frac (2993321023549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2993321023551 : Int) * (2199023255552 : Int) = (2993321023551 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.hi) = N3.frac (2993321023551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082F01AtanValue.lo = N3.frac (1692268965149) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G030082F01AtanValue.hi = N3.frac (1692268965151) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2993321023549 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794297767997 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.lo) - (1 : Rat)) = N3.frac (794297767997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (782070869133771837061 : Int) * (794297767997 : Int) * (441093093559105389926694256640000 : Int) = (621197145768428850991410664336817 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.lo) - (1 : Rat))) = N3.frac (621197145768428850991410664336817) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (1692268965149 : Int) * (344603979343051085880229888 : Int) = (65547706021787000971203125 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082F01AtanValue.lo) = N3.frac (65547706021787000971203125) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((621197145768428850991410664336817 : Int) * 344603979343051085880229888 + (65547706021787000971203125 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (705098209476316212234550664336817 : Int) * 441093093559105389926694256640000 * 344603979343051085880229888 := rfl
  have hBridge57 : ((q11EdgeS001G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F01AtanValue.lo)) = N3.frac (705098209476316212234550664336817) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2993321023551 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794297767999 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.hi) - (1 : Rat)) = N3.frac (794297767999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (782070869133771837061 : Int) * (794297767999 : Int) * (441093093559105389926694256640000 : Int) = (621197145769992992729678208010939 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.hi) - (1 : Rat))) = N3.frac (621197145769992992729678208010939) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (1692268965151 : Int) * (344603979343051085880229888 : Int) = (65547706021864468214734375 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082F01AtanValue.hi) = N3.frac (65547706021864468214734375) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((621197145769992992729678208010939 : Int) * 344603979343051085880229888 + (65547706021864468214734375 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (705098209477979512044538208010939 : Int) * 441093093559105389926694256640000 * 344603979343051085880229888 := rfl
  have hBridge77 : ((q11EdgeS001G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F01AtanValue.hi)) = N3.frac (705098209477979512044538208010939) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1757596505961 : Int) * 441093093559105389926694256640000 ≤ (705098209476316212234550664336817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235359861989175859325627365588992 rfl
  have hInt80 : (705098209476316212234550664336817 : Int) * 1099511627776 < ((1757596505961 : Int)+1) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205733231569929530601066891051007 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F01AtanValue.lo))) = N3.frac (1757596505961) 1099511627776 := root129_rdn_cert (1757596505961 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1757596505966 : Int)-1) * 441093093559105389926694256640000 < (705098209477979512044538208010939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299804969311669947036622246641663 rfl
  have hInt84 : (705098209477979512044538208010939 : Int) * 1099511627776 ≤ (1757596505966 : Int) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141288124247435442890072009998336 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F01AtanValue.hi))) = N3.frac (1757596505966) 1099511627776 := root129_rup_cert (1757596505966 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082F01.g.lo = N3.frac (1757596505961) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1757596505961 : Int) * 1099511627776 = (1757596505961 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F01AtanValue.lo))) = q11EdgeS001G030082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082F01.g.hi = N3.frac (878798252983) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1757596505966 : Int) * 549755813888 = (878798252983 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F01AtanValue.hi))) = q11EdgeS001G030082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082F01.l.lo = N3.frac (2993321023549) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2993321023549 : Int) * 2199023255552 = (2993321023549 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.lo) = q11EdgeS001G030082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082F01.l.hi = N3.frac (2993321023551) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2993321023551 : Int) * 2199023255552 = (2993321023551 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F01LogValue.hi) = q11EdgeS001G030082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082F01.a.lo = N3.frac (1692268965149) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692268965149 : Int) * 1099511627776 = (1692268965149 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G030082F01AtanValue.lo = q11EdgeS001G030082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082F01.a.hi = N3.frac (1692268965151) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692268965151 : Int) * 1099511627776 = (1692268965151 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G030082F01AtanValue.hi = q11EdgeS001G030082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082F01_exact : edge (q11EdgeS001G030082X + frequencyEdge 1) q11EdgeS001G030082Y = q11EdgeS001G030082F01 := by
  rw [q11EdgeS001G030082F01U_exact]
  exact q11EdgeS001G030082F01AtU_exact

end Li2Lean.P0.Q11Data
end
