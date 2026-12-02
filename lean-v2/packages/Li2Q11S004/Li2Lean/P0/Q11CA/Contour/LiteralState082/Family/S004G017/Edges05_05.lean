/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G017.Coordinates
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
def q11EdgeS004G017082P05U : Rat := ((217561773989700344093 : Rat) / 177435598917576722500)
def q11EdgeS004G017082P05LogArgument : Rat := ((64692406639617967313399647375802599992649 : Rat) / 31483391763239153777282151673842006250000)
def q11EdgeS004G017082P05AtanArgument : Rat := ((217561773989700344093 : Rat) / 131754624731250000000)
theorem q11EdgeS004G017082P05U_exact : q11EdgeS004G017082X - pinnedEdge 5 = q11EdgeS004G017082P05U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 32 - (28 : Int) * 354871197835153445000) * (177435598917576722500 : Int) = (217561773989700344093 : Int) * 354871197835153445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G017082X - pinnedEdge 5) = N3.frac (217561773989700344093) (177435598917576722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082P05U = N3.frac (217561773989700344093) (177435598917576722500) := rfl
  have hInt9 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (217561773989700344093 : Int) * 177435598917576722500 = (217561773989700344093 : Int) * 177435598917576722500 := rfl
  have hBridge12 : (q11EdgeS004G017082X - pinnedEdge 5) = q11EdgeS004G017082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082P05LogArgument_exact : q11EdgeS004G017082P05U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082P05LogArgument := by
  have hBridge1 : q11EdgeS004G017082P05U = N3.frac (217561773989700344093) (177435598917576722500) := rfl
  have hInt2 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217561773989700344093 : Int) * (217561773989700344093 : Int) * (31483391763239153777282151673842006250000 : Int) = (47333125501545453178673084875802599992649 : Int) * 177435598917576722500 * 177435598917576722500 := rfl
  have hBridge6 : (q11EdgeS004G017082P05U * q11EdgeS004G017082P05U) = N3.frac (47333125501545453178673084875802599992649) (31483391763239153777282151673842006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05U ^ 2) = (q11EdgeS004G017082P05U * q11EdgeS004G017082P05U) := pow_two q11EdgeS004G017082P05U
  have hBridge8 : (q11EdgeS004G017082P05U ^ 2) = N3.frac (47333125501545453178673084875802599992649) (31483391763239153777282151673842006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((47333125501545453178673084875802599992649 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 31483391763239153777282151673842006250000) * (31483391763239153777282151673842006250000 : Int) = (64692406639617967313399647375802599992649 : Int) * 31483391763239153777282151673842006250000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082P05U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (64692406639617967313399647375802599992649) (31483391763239153777282151673842006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082P05LogArgument = N3.frac (64692406639617967313399647375802599992649) (31483391763239153777282151673842006250000) := rfl
  have hInt23 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64692406639617967313399647375802599992649 : Int) * 31483391763239153777282151673842006250000 = (64692406639617967313399647375802599992649 : Int) * 31483391763239153777282151673842006250000 := rfl
  have hBridge26 : ((q11EdgeS004G017082P05U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082P05AtanArgument_exact : q11EdgeS004G017082P05U / q11EdgeS004G017082Y = q11EdgeS004G017082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G017082P05U = N3.frac (217561773989700344093) (177435598917576722500) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (217561773989700344093 : Int) * 70974239567030689 * (131754624731250000000 : Int) = (217561773989700344093 : Int) * 177435598917576722500 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082P05U / q11EdgeS004G017082Y) = N3.frac (217561773989700344093) (131754624731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082P05AtanArgument = N3.frac (217561773989700344093) (131754624731250000000) := rfl
  have hInt10 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (217561773989700344093 : Int) * 131754624731250000000 = (217561773989700344093 : Int) * 131754624731250000000 := rfl
  have hBridge13 : (q11EdgeS004G017082P05U / q11EdgeS004G017082Y) = q11EdgeS004G017082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082P05LogK : Int := 1
def q11EdgeS004G017082P05LogDown : Rat := ((141205508177 : Rat) / 137438953472)
def q11EdgeS004G017082P05LogUp : Rat := ((1129644065417 : Rat) / 1099511627776)
def q11EdgeS004G017082P05LogY : Rat := ((3766554705 : Rat) / 278644461649)
theorem q11EdgeS004G017082P05LogK_exact : logRed q11EdgeS004G017082P05LogArgument = q11EdgeS004G017082P05LogK := by
  have hBridge1 : q11EdgeS004G017082P05LogArgument = N3.frac (64692406639617967313399647375802599992649) (31483391763239153777282151673842006250000) := rfl
  have hInt2 : (31483391763239153777282151673842006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5763933562326892688668531750913955109849 : Int) * 64692406639617967313399647375802599992649 + (-11843791693790150035489777063151350246302 : Int) * 31483391763239153777282151673842006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082P05LogArgument.num = (64692406639617967313399647375802599992649 : Int) ∧ q11EdgeS004G017082P05LogArgument.den = (31483391763239153777282151673842006250000 : Nat) := N3.canonical hInt2 (5763933562326892688668531750913955109849) (-11843791693790150035489777063151350246302) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 64692406639617967313399647375802599992649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (64692406639617967313399647375802599992649 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 64692406639617967313399647375802599992649 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 31483391763239153777282151673842006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31483391763239153777282151673842006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31483391763239153777282151673842006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62966783526478307554564303347684012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64692406639617967313399647375802599992649 : Int) * 1 * (62966783526478307554564303347684012500000 : Int) = (64692406639617967313399647375802599992649 : Int) * 31483391763239153777282151673842006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082P05LogArgument / pow2z (1 : Int)) = N3.frac (64692406639617967313399647375802599992649) (62966783526478307554564303347684012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (62966783526478307554564303347684012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62966783526478307554564303347684012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (64692406639617967313399647375802599992649 : Int) * 3 ≤ (4 : Int) * 62966783526478307554564303347684012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57789914187059328278058271263328250022053 rfl
  have hBridge42 : (q11EdgeS004G017082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (62966783526478307554564303347684012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62966783526478307554564303347684012499999 rfl
  have hInt45 : (2 : Int) * 62966783526478307554564303347684012500000 ≤ (64692406639617967313399647375802599992649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68143652865897286831070335432039774977947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G017082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64692406639617967313399647375802599992649 : Int) - (Nat.log2 31483391763239153777282151673842006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G017082P05LogDown_exact : rdn (q11EdgeS004G017082P05LogArgument / pow2z q11EdgeS004G017082P05LogK) = q11EdgeS004G017082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P05LogArgument = N3.frac (64692406639617967313399647375802599992649) (31483391763239153777282151673842006250000) := rfl
  have hInt10 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62966783526478307554564303347684012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64692406639617967313399647375802599992649 : Int) * 1 * (62966783526478307554564303347684012500000 : Int) = (64692406639617967313399647375802599992649 : Int) * 31483391763239153777282151673842006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P05LogArgument / pow2z q11EdgeS004G017082P05LogK) = N3.frac (64692406639617967313399647375802599992649) (62966783526478307554564303347684012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62966783526478307554564303347684012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1129644065416 : Int) * 62966783526478307554564303347684012500000 ≤ (64692406639617967313399647375802599992649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53089024259202942323497103723145924218624 rfl
  have hInt18 : (64692406639617967313399647375802599992649 : Int) * 1099511627776 < ((1129644065416 : Int)+1) * 62966783526478307554564303347684012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9877759267275365231067199624538088281375 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082P05LogArgument / pow2z q11EdgeS004G017082P05LogK)) = N3.frac (1129644065416) 1099511627776 := root129_rdn_cert (1129644065416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P05LogDown = N3.frac (141205508177) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129644065416 : Int) * 137438953472 = (141205508177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082P05LogArgument / pow2z q11EdgeS004G017082P05LogK)) = q11EdgeS004G017082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P05LogUp_exact : rup (q11EdgeS004G017082P05LogArgument / pow2z q11EdgeS004G017082P05LogK) = q11EdgeS004G017082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P05LogArgument = N3.frac (64692406639617967313399647375802599992649) (31483391763239153777282151673842006250000) := rfl
  have hInt10 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62966783526478307554564303347684012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64692406639617967313399647375802599992649 : Int) * 1 * (62966783526478307554564303347684012500000 : Int) = (64692406639617967313399647375802599992649 : Int) * 31483391763239153777282151673842006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P05LogArgument / pow2z q11EdgeS004G017082P05LogK) = N3.frac (64692406639617967313399647375802599992649) (62966783526478307554564303347684012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62966783526478307554564303347684012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1129644065417 : Int)-1) * 62966783526478307554564303347684012500000 < (64692406639617967313399647375802599992649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53089024259202942323497103723145924218623 rfl
  have hInt18 : (64692406639617967313399647375802599992649 : Int) * 1099511627776 ≤ (1129644065417 : Int) * 62966783526478307554564303347684012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9877759267275365231067199624538088281376 rfl
  have hBridge19 : (rup (q11EdgeS004G017082P05LogArgument / pow2z q11EdgeS004G017082P05LogK)) = N3.frac (1129644065417) 1099511627776 := root129_rup_cert (1129644065417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P05LogUp = N3.frac (1129644065417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129644065417 : Int) * 1099511627776 = (1129644065417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082P05LogArgument / pow2z q11EdgeS004G017082P05LogK)) = q11EdgeS004G017082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P05LogY_exact : logCoordinate q11EdgeS004G017082P05LogDown = q11EdgeS004G017082P05LogY := by
  have hBridge1 : q11EdgeS004G017082P05LogDown = N3.frac (141205508177) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((141205508177 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (3766554705 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082P05LogDown - (1 : Rat)) = N3.frac (3766554705) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((141205508177 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (278644461649 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082P05LogDown + (1 : Rat)) = N3.frac (278644461649) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3766554705 : Int) * 137438953472 * (278644461649 : Int) = (3766554705 : Int) * 137438953472 * (278644461649 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082P05LogDown - (1 : Rat)) / (q11EdgeS004G017082P05LogDown + (1 : Rat))) = N3.frac (3766554705) (278644461649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082P05LogDown = ((q11EdgeS004G017082P05LogDown - (1 : Rat)) / (q11EdgeS004G017082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082P05LogDown = N3.frac (3766554705) (278644461649) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt23 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3766554705 : Int) * 278644461649 = (3766554705 : Int) * 278644461649 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082P05LogDown = q11EdgeS004G017082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082P05LogH0 : Rat := ((217280790680311203562273860936205355558597676891867206270720813699380689949711447922329196887701980444481238260673052 : Rat) / 217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077)
def q11EdgeS004G017082P05LogH1 : Rat := ((2798605381336151440415046380255296853187931514808680970396364711422885468308260844810908565357 : Rat) / 8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031)
def q11EdgeS004G017082P05LogH2 : Rat := ((36045404531038055787727697870931970563183683467855183280208328291629152 : Rat) / 180203500092237451837164112484098373140965793567423085406190288947276385)
def q11EdgeS004G017082P05LogH3 : Rat := ((66321764461710154947189474305888833848728389111 : Rat) / 464186373016161406303356349539728406161186356877)
def q11EdgeS004G017082P05LogH4 : Rat := ((854197778493383168524436 : Rat) / 7686630864758442148120899)
def q11EdgeS004G017082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P05LogP1 : Rat := ((14186934345757637025 : Rat) / 77642736007661031799201)
def q11EdgeS004G017082P05LogP2 : Rat := ((201269106130837672487606261111650850625 : Rat) / 6028394454755342939004627916100368911184238401)
def q11EdgeS004G017082P05LogP3 : Rat := ((2855391594507519966227659967543351689420281558931244390625 : Rat) / 468061039200616758018608084374281488677833230045254767288805945317601)
def q11EdgeS004G017082P05LogP4 : Rat := ((40509253082706398762521113049863186129571507120472918633917438695286062890625 : Rat) / 36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801)
def q11EdgeS004G017082P05LogP5 : Rat := ((574702113880035844145830032421631910443532655497079123189435211587454107571554205228041025390625 : Rat) / 2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001)
def q11EdgeS004G017082P05LogP6 : Rat := ((8153261157984197326964824839346923603138896359674069371559841267505246854955571156563416082858487302570527587890625 : Rat) / 219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201)
theorem q11EdgeS004G017082P05LogH6_exact : hsum (q11EdgeS004G017082P05LogY ^ 2) 6 0 = q11EdgeS004G017082P05LogH6 := by
  have hBridge1 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt2 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge6 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge8 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082P05LogH5_exact : hsum (q11EdgeS004G017082P05LogY ^ 2) 5 1 = q11EdgeS004G017082P05LogH5 := by
  have hBridge1 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt2 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge6 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge8 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14186934345757637025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77642736007661031799201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH6)) = q11EdgeS004G017082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 5 0 q11EdgeS004G017082P05LogH6 q11EdgeS004G017082P05LogH5 q11EdgeS004G017082P05LogH6_exact hBridge32
theorem q11EdgeS004G017082P05LogH4_exact : hsum (q11EdgeS004G017082P05LogY ^ 2) 4 2 = q11EdgeS004G017082P05LogH4 := by
  have hBridge1 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt2 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge6 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge8 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P05LogH4 = N3.frac (854197778493383168524436) (7686630864758442148120899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (854070096084271349791211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14186934345757637025 : Int) * (1 : Int) * (854070096084271349791211 : Int) = (14186934345757637025 : Int) * 77642736007661031799201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH5) = N3.frac (14186934345757637025) (854070096084271349791211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (854070096084271349791211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7686630864758442148120899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 854070096084271349791211 + (14186934345757637025 : Int) * 9) * (7686630864758442148120899 : Int) = (854197778493383168524436 : Int) * 9 * 854070096084271349791211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH5)) = N3.frac (854197778493383168524436) (7686630864758442148120899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7686630864758442148120899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7686630864758442148120899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (854197778493383168524436 : Int) * 7686630864758442148120899 = (854197778493383168524436 : Int) * 7686630864758442148120899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH5)) = q11EdgeS004G017082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 4 1 q11EdgeS004G017082P05LogH5 q11EdgeS004G017082P05LogH4 q11EdgeS004G017082P05LogH5_exact hBridge32
theorem q11EdgeS004G017082P05LogH3_exact : hsum (q11EdgeS004G017082P05LogY ^ 2) 3 3 = q11EdgeS004G017082P05LogH3 := by
  have hBridge1 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt2 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge6 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge8 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P05LogH3 = N3.frac (66321764461710154947189474305888833848728389111) (464186373016161406303356349539728406161186356877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P05LogH4 = N3.frac (854197778493383168524436) (7686630864758442148120899) := rfl
  have hInt19 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7686630864758442148120899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66312339002308772329050907077104058023026622411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14186934345757637025 : Int) * (854197778493383168524436 : Int) * (66312339002308772329050907077104058023026622411 : Int) = (1346494200197516876938175540682260814538100 : Int) * 77642736007661031799201 * 7686630864758442148120899 := rfl
  have hBridge23 : ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH4) = N3.frac (1346494200197516876938175540682260814538100) (66312339002308772329050907077104058023026622411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66312339002308772329050907077104058023026622411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (464186373016161406303356349539728406161186356877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66312339002308772329050907077104058023026622411 + (1346494200197516876938175540682260814538100 : Int) * 7) * (464186373016161406303356349539728406161186356877 : Int) = (66321764461710154947189474305888833848728389111 : Int) * 7 * 66312339002308772329050907077104058023026622411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH4)) = N3.frac (66321764461710154947189474305888833848728389111) (464186373016161406303356349539728406161186356877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (464186373016161406303356349539728406161186356877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (464186373016161406303356349539728406161186356877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66321764461710154947189474305888833848728389111 : Int) * 464186373016161406303356349539728406161186356877 = (66321764461710154947189474305888833848728389111 : Int) * 464186373016161406303356349539728406161186356877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH4)) = q11EdgeS004G017082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 3 2 q11EdgeS004G017082P05LogH4 q11EdgeS004G017082P05LogH3 q11EdgeS004G017082P05LogH4_exact hBridge32
theorem q11EdgeS004G017082P05LogH2_exact : hsum (q11EdgeS004G017082P05LogY ^ 2) 2 4 = q11EdgeS004G017082P05LogH2 := by
  have hBridge1 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt2 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge6 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge8 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P05LogH2 = N3.frac (36045404531038055787727697870931970563183683467855183280208328291629152) (180203500092237451837164112484098373140965793567423085406190288947276385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P05LogH3 = N3.frac (66321764461710154947189474305888833848728389111) (464186373016161406303356349539728406161186356877) := rfl
  have hInt19 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (464186373016161406303356349539728406161186356877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36040700018447490367432822496819674628193158713484617081238057789455277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14186934345757637025 : Int) * (66321764461710154947189474305888833848728389111 : Int) * (36040700018447490367432822496819674628193158713484617081238057789455277 : Int) = (940902518113084058975074822459186998104950874113239794054100434775 : Int) * 77642736007661031799201 * 464186373016161406303356349539728406161186356877 := rfl
  have hBridge23 : ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH3) = N3.frac (940902518113084058975074822459186998104950874113239794054100434775) (36040700018447490367432822496819674628193158713484617081238057789455277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36040700018447490367432822496819674628193158713484617081238057789455277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180203500092237451837164112484098373140965793567423085406190288947276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36040700018447490367432822496819674628193158713484617081238057789455277 + (940902518113084058975074822459186998104950874113239794054100434775 : Int) * 5) * (180203500092237451837164112484098373140965793567423085406190288947276385 : Int) = (36045404531038055787727697870931970563183683467855183280208328291629152 : Int) * 5 * 36040700018447490367432822496819674628193158713484617081238057789455277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH3)) = N3.frac (36045404531038055787727697870931970563183683467855183280208328291629152) (180203500092237451837164112484098373140965793567423085406190288947276385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180203500092237451837164112484098373140965793567423085406190288947276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180203500092237451837164112484098373140965793567423085406190288947276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36045404531038055787727697870931970563183683467855183280208328291629152 : Int) * 180203500092237451837164112484098373140965793567423085406190288947276385 = (36045404531038055787727697870931970563183683467855183280208328291629152 : Int) * 180203500092237451837164112484098373140965793567423085406190288947276385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH3)) = q11EdgeS004G017082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 2 3 q11EdgeS004G017082P05LogH3 q11EdgeS004G017082P05LogH2 q11EdgeS004G017082P05LogH3_exact hBridge32
theorem q11EdgeS004G017082P05LogH1_exact : hsum (q11EdgeS004G017082P05LogY ^ 2) 1 5 = q11EdgeS004G017082P05LogH1 := by
  have hBridge1 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt2 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge6 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge8 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P05LogH1 = N3.frac (2798605381336151440415046380255296853187931514808680970396364711422885468308260844810908565357) (8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P05LogH2 = N3.frac (36045404531038055787727697870931970563183683467855183280208328291629152) (180203500092237451837164112484098373140965793567423085406190288947276385) := rfl
  have hInt19 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180203500092237451837164112484098373140965793567423085406190288947276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2798298557063622573367919925875787829471011680014467809518183480557533390965217373601033833677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14186934345757637025 : Int) * (36045404531038055787727697870931970563183683467855183280208328291629152 : Int) * (2798298557063622573367919925875787829471011680014467809518183480557533390965217373601033833677 : Int) = (102274757509622349042151459836341238973278264737720292727076955117359114347823736624910560 : Int) * 77642736007661031799201 * 180203500092237451837164112484098373140965793567423085406190288947276385 := rfl
  have hBridge23 : ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH2) = N3.frac (102274757509622349042151459836341238973278264737720292727076955117359114347823736624910560) (2798298557063622573367919925875787829471011680014467809518183480557533390965217373601033833677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2798298557063622573367919925875787829471011680014467809518183480557533390965217373601033833677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2798298557063622573367919925875787829471011680014467809518183480557533390965217373601033833677 + (102274757509622349042151459836341238973278264737720292727076955117359114347823736624910560 : Int) * 3) * (8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031 : Int) = (2798605381336151440415046380255296853187931514808680970396364711422885468308260844810908565357 : Int) * 3 * 2798298557063622573367919925875787829471011680014467809518183480557533390965217373601033833677 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH2)) = N3.frac (2798605381336151440415046380255296853187931514808680970396364711422885468308260844810908565357) (8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2798605381336151440415046380255296853187931514808680970396364711422885468308260844810908565357 : Int) * 8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031 = (2798605381336151440415046380255296853187931514808680970396364711422885468308260844810908565357 : Int) * 8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH2)) = q11EdgeS004G017082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 1 4 q11EdgeS004G017082P05LogH2 q11EdgeS004G017082P05LogH1 q11EdgeS004G017082P05LogH2_exact hBridge32
theorem q11EdgeS004G017082P05LogH0_exact : hsum (q11EdgeS004G017082P05LogY ^ 2) 0 6 = q11EdgeS004G017082P05LogH0 := by
  have hBridge1 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt2 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge6 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge8 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P05LogH0 = N3.frac (217280790680311203562273860936205355558597676891867206270720813699380689949711447922329196887701980444481238260673052) (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P05LogH1 = N3.frac (2798605381336151440415046380255296853187931514808680970396364711422885468308260844810908565357) (8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031) := rfl
  have hInt19 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14186934345757637025 : Int) * (2798605381336151440415046380255296853187931514808680970396364711422885468308260844810908565357 : Int) * (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 : Int) = (13234543601566665305136651616359107099811976731762772787282502427405520833373764429863798761968141313056365180975 : Int) * 77642736007661031799201 * 8394895671190867720103759777627363488413035040043403428554550441672600172895652120803101501031 := rfl
  have hBridge23 : ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH1) = N3.frac (13234543601566665305136651616359107099811976731762772787282502427405520833373764429863798761968141313056365180975) (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 + (13234543601566665305136651616359107099811976731762772787282502427405520833373764429863798761968141313056365180975 : Int) * 1) * (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 : Int) = (217280790680311203562273860936205355558597676891867206270720813699380689949711447922329196887701980444481238260673052 : Int) * 1 * 217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH1)) = N3.frac (217280790680311203562273860936205355558597676891867206270720813699380689949711447922329196887701980444481238260673052) (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217280790680311203562273860936205355558597676891867206270720813699380689949711447922329196887701980444481238260673052 : Int) * 217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 = (217280790680311203562273860936205355558597676891867206270720813699380689949711447922329196887701980444481238260673052 : Int) * 217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P05LogY ^ 2) * q11EdgeS004G017082P05LogH1)) = q11EdgeS004G017082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 0 5 q11EdgeS004G017082P05LogH1 q11EdgeS004G017082P05LogH0 q11EdgeS004G017082P05LogH1_exact hBridge32
theorem q11EdgeS004G017082P05LogP0_exact : (q11EdgeS004G017082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P05LogP0 := by
  have hBridge1 : q11EdgeS004G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082P05LogP1_exact : (q11EdgeS004G017082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P05LogP1 := by
  have hBridge1 : q11EdgeS004G017082P05LogP1 = N3.frac (14186934345757637025) (77642736007661031799201) := rfl
  have hBridge2 : q11EdgeS004G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt4 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge8 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge10 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14186934345757637025 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 1 * 77642736007661031799201 := rfl
  have hBridge15 : (q11EdgeS004G017082P05LogP0 * (q11EdgeS004G017082P05LogY ^ 2)) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14186934345757637025 : Int) * 77642736007661031799201 = (14186934345757637025 : Int) * 77642736007661031799201 := rfl
  have hBridge19 : (q11EdgeS004G017082P05LogP0 * (q11EdgeS004G017082P05LogY ^ 2)) = q11EdgeS004G017082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 0 q11EdgeS004G017082P05LogP0 q11EdgeS004G017082P05LogP1 q11EdgeS004G017082P05LogP0_exact hBridge19
theorem q11EdgeS004G017082P05LogP2_exact : (q11EdgeS004G017082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P05LogP2 := by
  have hBridge1 : q11EdgeS004G017082P05LogP2 = N3.frac (201269106130837672487606261111650850625) (6028394454755342939004627916100368911184238401) := rfl
  have hBridge2 : q11EdgeS004G017082P05LogP1 = N3.frac (14186934345757637025) (77642736007661031799201) := rfl
  have hBridge3 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt4 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge8 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge10 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge9.trans hBridge8
  have hInt11 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6028394454755342939004627916100368911184238401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14186934345757637025 : Int) * (14186934345757637025 : Int) * (6028394454755342939004627916100368911184238401 : Int) = (201269106130837672487606261111650850625 : Int) * 77642736007661031799201 * 77642736007661031799201 := rfl
  have hBridge15 : (q11EdgeS004G017082P05LogP1 * (q11EdgeS004G017082P05LogY ^ 2)) = N3.frac (201269106130837672487606261111650850625) (6028394454755342939004627916100368911184238401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6028394454755342939004627916100368911184238401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6028394454755342939004627916100368911184238401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201269106130837672487606261111650850625 : Int) * 6028394454755342939004627916100368911184238401 = (201269106130837672487606261111650850625 : Int) * 6028394454755342939004627916100368911184238401 := rfl
  have hBridge19 : (q11EdgeS004G017082P05LogP1 * (q11EdgeS004G017082P05LogY ^ 2)) = q11EdgeS004G017082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 1 q11EdgeS004G017082P05LogP1 q11EdgeS004G017082P05LogP2 q11EdgeS004G017082P05LogP1_exact hBridge19
theorem q11EdgeS004G017082P05LogP3_exact : (q11EdgeS004G017082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P05LogP3 := by
  have hBridge1 : q11EdgeS004G017082P05LogP3 = N3.frac (2855391594507519966227659967543351689420281558931244390625) (468061039200616758018608084374281488677833230045254767288805945317601) := rfl
  have hBridge2 : q11EdgeS004G017082P05LogP2 = N3.frac (201269106130837672487606261111650850625) (6028394454755342939004627916100368911184238401) := rfl
  have hBridge3 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt4 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge8 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge10 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge9.trans hBridge8
  have hInt11 : (6028394454755342939004627916100368911184238401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468061039200616758018608084374281488677833230045254767288805945317601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201269106130837672487606261111650850625 : Int) * (14186934345757637025 : Int) * (468061039200616758018608084374281488677833230045254767288805945317601 : Int) = (2855391594507519966227659967543351689420281558931244390625 : Int) * 6028394454755342939004627916100368911184238401 * 77642736007661031799201 := rfl
  have hBridge15 : (q11EdgeS004G017082P05LogP2 * (q11EdgeS004G017082P05LogY ^ 2)) = N3.frac (2855391594507519966227659967543351689420281558931244390625) (468061039200616758018608084374281488677833230045254767288805945317601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468061039200616758018608084374281488677833230045254767288805945317601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468061039200616758018608084374281488677833230045254767288805945317601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2855391594507519966227659967543351689420281558931244390625 : Int) * 468061039200616758018608084374281488677833230045254767288805945317601 = (2855391594507519966227659967543351689420281558931244390625 : Int) * 468061039200616758018608084374281488677833230045254767288805945317601 := rfl
  have hBridge19 : (q11EdgeS004G017082P05LogP2 * (q11EdgeS004G017082P05LogY ^ 2)) = q11EdgeS004G017082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 2 q11EdgeS004G017082P05LogP2 q11EdgeS004G017082P05LogP3 q11EdgeS004G017082P05LogP2_exact hBridge19
theorem q11EdgeS004G017082P05LogP4_exact : (q11EdgeS004G017082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P05LogP4 := by
  have hBridge1 : q11EdgeS004G017082P05LogP4 = N3.frac (40509253082706398762521113049863186129571507120472918633917438695286062890625) (36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801) := rfl
  have hBridge2 : q11EdgeS004G017082P05LogP3 = N3.frac (2855391594507519966227659967543351689420281558931244390625) (468061039200616758018608084374281488677833230045254767288805945317601) := rfl
  have hBridge3 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt4 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge8 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge10 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge9.trans hBridge8
  have hInt11 : (468061039200616758018608084374281488677833230045254767288805945317601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2855391594507519966227659967543351689420281558931244390625 : Int) * (14186934345757637025 : Int) * (36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801 : Int) = (40509253082706398762521113049863186129571507120472918633917438695286062890625 : Int) * 468061039200616758018608084374281488677833230045254767288805945317601 * 77642736007661031799201 := rfl
  have hBridge15 : (q11EdgeS004G017082P05LogP3 * (q11EdgeS004G017082P05LogY ^ 2)) = N3.frac (40509253082706398762521113049863186129571507120472918633917438695286062890625) (36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40509253082706398762521113049863186129571507120472918633917438695286062890625 : Int) * 36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801 = (40509253082706398762521113049863186129571507120472918633917438695286062890625 : Int) * 36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801 := rfl
  have hBridge19 : (q11EdgeS004G017082P05LogP3 * (q11EdgeS004G017082P05LogY ^ 2)) = q11EdgeS004G017082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 3 q11EdgeS004G017082P05LogP3 q11EdgeS004G017082P05LogP4 q11EdgeS004G017082P05LogP3_exact hBridge19
theorem q11EdgeS004G017082P05LogP5_exact : (q11EdgeS004G017082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P05LogP5 := by
  have hBridge1 : q11EdgeS004G017082P05LogP5 = N3.frac (574702113880035844145830032421631910443532655497079123189435211587454107571554205228041025390625) (2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001) := rfl
  have hBridge2 : q11EdgeS004G017082P05LogP4 = N3.frac (40509253082706398762521113049863186129571507120472918633917438695286062890625) (36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801) := rfl
  have hBridge3 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt4 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge8 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge10 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge9.trans hBridge8
  have hInt11 : (36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40509253082706398762521113049863186129571507120472918633917438695286062890625 : Int) * (14186934345757637025 : Int) * (2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001 : Int) = (574702113880035844145830032421631910443532655497079123189435211587454107571554205228041025390625 : Int) * 36341539702124968485297661375010231551571580259928153370366019228019914168379446410403036801 * 77642736007661031799201 := rfl
  have hBridge15 : (q11EdgeS004G017082P05LogP4 * (q11EdgeS004G017082P05LogY ^ 2)) = N3.frac (574702113880035844145830032421631910443532655497079123189435211587454107571554205228041025390625) (2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (574702113880035844145830032421631910443532655497079123189435211587454107571554205228041025390625 : Int) * 2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001 = (574702113880035844145830032421631910443532655497079123189435211587454107571554205228041025390625 : Int) * 2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001 := rfl
  have hBridge19 : (q11EdgeS004G017082P05LogP4 * (q11EdgeS004G017082P05LogY ^ 2)) = q11EdgeS004G017082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 4 q11EdgeS004G017082P05LogP4 q11EdgeS004G017082P05LogP5 q11EdgeS004G017082P05LogP4_exact hBridge19
theorem q11EdgeS004G017082P05LogP6_exact : (q11EdgeS004G017082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P05LogP6 := by
  have hBridge1 : q11EdgeS004G017082P05LogP6 = N3.frac (8153261157984197326964824839346923603138896359674069371559841267505246854955571156563416082858487302570527587890625) (219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201) := rfl
  have hBridge2 : q11EdgeS004G017082P05LogP5 = N3.frac (574702113880035844145830032421631910443532655497079123189435211587454107571554205228041025390625) (2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001) := rfl
  have hBridge3 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hInt4 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge8 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge10 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge9.trans hBridge8
  have hInt11 : (2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (574702113880035844145830032421631910443532655497079123189435211587454107571554205228041025390625 : Int) * (14186934345757637025 : Int) * (219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201 : Int) = (8153261157984197326964824839346923603138896359674069371559841267505246854955571156563416082858487302570527587890625 : Int) * 2821656573204021258402191224475181772097374869027733032440695210350042654920494469583108221934285874067119245396001 * 77642736007661031799201 := rfl
  have hBridge15 : (q11EdgeS004G017082P05LogP5 * (q11EdgeS004G017082P05LogY ^ 2)) = N3.frac (8153261157984197326964824839346923603138896359674069371559841267505246854955571156563416082858487302570527587890625) (219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8153261157984197326964824839346923603138896359674069371559841267505246854955571156563416082858487302570527587890625 : Int) * 219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201 = (8153261157984197326964824839346923603138896359674069371559841267505246854955571156563416082858487302570527587890625 : Int) * 219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201 := rfl
  have hBridge19 : (q11EdgeS004G017082P05LogP5 * (q11EdgeS004G017082P05LogY ^ 2)) = q11EdgeS004G017082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05LogY ^ 2) 5 q11EdgeS004G017082P05LogP5 q11EdgeS004G017082P05LogP6 q11EdgeS004G017082P05LogP5_exact hBridge19
def q11EdgeS004G017082P05LogPositive : QI := ⟨((791850320221 : Rat) / 1099511627776), ((791850320223 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P05LogPositive_exact : logPos q11EdgeS004G017082P05LogArgument q11EdgeS004G017082P05LogK = q11EdgeS004G017082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082P05LogArgument q11EdgeS004G017082P05LogK q11EdgeS004G017082P05LogDown q11EdgeS004G017082P05LogUp q11EdgeS004G017082P05LogY q11EdgeS004G017082P05LogH0 q11EdgeS004G017082P05LogP6 q11EdgeS004G017082P05LogPositive
    q11EdgeS004G017082P05LogDown_exact q11EdgeS004G017082P05LogUp_exact q11EdgeS004G017082P05LogY_exact q11EdgeS004G017082P05LogH0_exact q11EdgeS004G017082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P05LogDown = N3.frac (141205508177) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G017082P05LogUp = N3.frac (1129644065417) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082P05LogY = N3.frac (3766554705) (278644461649) := rfl
  have hBridge7 : q11EdgeS004G017082P05LogH0 = N3.frac (217280790680311203562273860936205355558597676891867206270720813699380689949711447922329196887701980444481238260673052) (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077) := rfl
  have hBridge8 : q11EdgeS004G017082P05LogP6 = N3.frac (8153261157984197326964824839346923603138896359674069371559841267505246854955571156563416082858487302570527587890625) (219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (141205508177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141205508176 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (278644461649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278644461648 rfl
  have hInt15 : (0 : Int) * 278644461649 ≤ (3766554705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3766554705 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G017082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3766554705 : Int) * (217280790680311203562273860936205355558597676891867206270720813699380689949711447922329196887701980444481238260673052 : Int) * (60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 : Int) = (818399984443046314641695371407779986825433983099132202014188984580830793316231867564211511096245251080978799254964100477309660 : Int) * 278644461649 * 217267556136709636896968724284588996451497864915135443497933531196953284428878074157899333088940012303168181895492077 := rfl
  have hBridge21 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0) = N3.frac (818399984443046314641695371407779986825433983099132202014188984580830793316231867564211511096245251080978799254964100477309660) (60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (818399984443046314641695371407779986825433983099132202014188984580830793316231867564211511096245251080978799254964100477309660 : Int) * (60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 : Int) = (1636799968886092629283390742815559973650867966198264404028377969161661586632463735128423022192490502161957598509928200954619320 : Int) * 1 * 60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) = N3.frac (1636799968886092629283390742815559973650867966198264404028377969161661586632463735128423022192490502161957598509928200954619320) (60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (61045745314522496194139035489035804110023198337481755769216361342954000786619732471360486021527409133968924729955691308356144726865405042847128146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3766554705 : Int) * (8153261157984197326964824839346923603138896359674069371559841267505246854955571156563416082858487302570527587890625 : Int) * (61045745314522496194139035489035804110023198337481755769216361342954000786619732471360486021527409133968924729955691308356144726865405042847128146449 : Int) = (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625 : Int) * 278644461649 * 219081136417561297438249646209948468057890598327417523848508829196758268372410303528933952256992017218605703972994422558727138976760395201 := rfl
  have hBridge31 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) = N3.frac (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625) (61045745314522496194139035489035804110023198337481755769216361342954000786619732471360486021527409133968924729955691308356144726865405042847128146449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (278644461649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3766554705 : Int) * (3766554705 : Int) * (77642736007661031799201 : Int) = (14186934345757637025 : Int) * 278644461649 * 278644461649 := rfl
  have hBridge36 : (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) = N3.frac (14186934345757637025) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G017082P05LogY ^ 2) = (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogY) := pow_two q11EdgeS004G017082P05LogY
  have hBridge38 : (q11EdgeS004G017082P05LogY ^ 2) = N3.frac (14186934345757637025) (77642736007661031799201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77642736007661031799201 - (14186934345757637025 : Int) * 1) * (77642736007661031799201 : Int) = (77628549073315274162176 : Int) * 1 * 77642736007661031799201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2)) = N3.frac (77628549073315274162176) (77642736007661031799201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (61045745314522496194139035489035804110023198337481755769216361342954000786619732471360486021527409133968924729955691308356144726865405042847128146449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77642736007661031799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61034590993778576003852553242307349333889804170533525233115620753873035573725270101655766664537953470070684806815342501609142483661735111343655092224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77628549073315274162176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625 : Int) * 77642736007661031799201 * (61034590993778576003852553242307349333889804170533525233115620753873035573725270101655766664537953470070684806815342501609142483661735111343655092224 : Int) = (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625 : Int) * 61045745314522496194139035489035804110023198337481755769216361342954000786619732471360486021527409133968924729955691308356144726865405042847128146449 * (77628549073315274162176 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))) = N3.frac (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625) (61034590993778576003852553242307349333889804170533525233115620753873035573725270101655766664537953470070684806815342501609142483661735111343655092224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (61034590993778576003852553242307349333889804170533525233115620753873035573725270101655766664537953470070684806815342501609142483661735111343655092224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (30517295496889288001926276621153674666944902085266762616557810376936517786862635050827883332268976735035342403407671250804571241830867555671827546112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625 : Int) * (30517295496889288001926276621153674666944902085266762616557810376936517786862635050827883332268976735035342403407671250804571241830867555671827546112 : Int) = (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625 : Int) * 1 * 61034590993778576003852553242307349333889804170533525233115620753873035573725270101655766664537953470070684806815342501609142483661735111343655092224 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2)))) = N3.frac (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625) (30517295496889288001926276621153674666944902085266762616557810376936517786862635050827883332268976735035342403407671250804571241830867555671827546112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G017082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G017082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G017082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1129644065417 : Int) * 137438953472 - (141205508177 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G017082P05LogUp - q11EdgeS004G017082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1129644065416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141205508177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1129644065416 : Int) = (1 : Int) * 1099511627776 * (141205508177 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G017082P05LogUp - q11EdgeS004G017082P05LogDown) / q11EdgeS004G017082P05LogDown) = N3.frac (1) (1129644065416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (30517295496889288001926276621153674666944902085266762616557810376936517786862635050827883332268976735035342403407671250804571241830867555671827546112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1636799968886092629283390742815559973650867966198264404028377969161661586632463735128423022192490502161957598509928200954619320 : Int) * 30517295496889288001926276621153674666944902085266762616557810376936517786862635050827883332268976735035342403407671250804571241830867555671827546112 - (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625 : Int) * 60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973) * (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 : Int) = (63531203353937477779192415764862105958361970783131018771896896246832142079990613775842358211415180682974752514231783087520964621109287831189337592035 : Int) * 60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 * 30517295496889288001926276621153674666944902085266762616557810376936517786862635050827883332268976735035342403407671250804571241830867555671827546112 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))))) = N3.frac (63531203353937477779192415764862105958361970783131018771896896246832142079990613775842358211415180682974752514231783087520964621109287831189337592035) (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G017082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((63531203353937477779192415764862105958361970783131018771896896246832142079990613775842358211415180682974752514231783087520964621109287831189337592035 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624) * (1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 : Int) = (806956509550413570281855747162977512313414217530513349435227286439731175532973794682332505494989000527030858718308225538218998959720062260087055430360639039931855679 : Int) * 2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))))) + ((q11EdgeS004G017082P05LogK : Rat) * L2.lo)) = N3.frac (806956509550413570281855747162977512313414217530513349435227286439731175532973794682332505494989000527030858718308225538218998959720062260087055430360639039931855679) (1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (30517295496889288001926276621153674666944902085266762616557810376936517786862635050827883332268976735035342403407671250804571241830867555671827546112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1636799968886092629283390742815559973650867966198264404028377969161661586632463735128423022192490502161957598509928200954619320 : Int) * 30517295496889288001926276621153674666944902085266762616557810376936517786862635050827883332268976735035342403407671250804571241830867555671827546112 + (30709704175699126757527784368143024224678362852037738257945113315175051153719359105716226477763305198679779280501734619140625 : Int) * 60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973) * (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 : Int) = (63531203353937477779197145059305163623882630061923712797627496714711355891682337323292895169292853464277032813109358636521561307118485098320685248285 : Int) * 60540401213507343019386117058269613583456793908950840725400546244360594528687105402787758689303821964271734621375498175609854973 * 30517295496889288001926276621153674666944902085266762616557810376936517786862635050827883332268976735035342403407671250804571241830867555671827546112 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))))) = N3.frac (63531203353937477779197145059305163623882630061923712797627496714711355891682337323292895169292853464277032813109358636521561307118485098320685248285) (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1129644065416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((63531203353937477779197145059305163623882630061923712797627496714711355891682337323292895169292853464277032813109358636521561307118485098320685248285 : Int) * 1129644065416 + (1 : Int) * 2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624) * (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 : Int) = (63531203356017630125587007073098101757976195795455747169371143615409757992642852346747516381467880110674630735864187281769550964718101034035388952349 : Int) * 2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 * 1129644065416 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))))) + ((q11EdgeS004G017082P05LogUp - q11EdgeS004G017082P05LogDown) / q11EdgeS004G017082P05LogDown)) = N3.frac (63531203356017630125587007073098101757976195795455747169371143615409757992642852346747516381467880110674630735864187281769550964718101034035388952349) (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G017082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((63531203356017630125587007073098101757976195795455747169371143615409757992642852346747516381467880110674630735864187281769550964718101034035388952349 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624) * (1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 : Int) = (806956509551405464216460593669809859694892788617470118113334073563002715523459553449426769544347903613985750513570140460383109004519487332355543048775983660534811841 : Int) * 2349831753260475176148323299828832949354757460565540721474951399024111869588422898913747016584711208597721365062390686311951985620976801786730721050624 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))))) + ((q11EdgeS004G017082P05LogUp - q11EdgeS004G017082P05LogDown) / q11EdgeS004G017082P05LogDown)) + ((q11EdgeS004G017082P05LogK : Rat) * L2.hi)) = N3.frac (806956509551405464216460593669809859694892788617470118113334073563002715523459553449426769544347903613985750513570140460383109004519487332355543048775983660534811841) (1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (791850320221 : Int) * 1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 ≤ (806956509550413570281855747162977512313414217530513349435227286439731175532973794682332505494989000527030858718308225538218998959720062260087055430360639039931855679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 726442649569352554553043108933674158434580648193539736275857432309138386957632048412189852487442744465695662517232522044589547642602444125070889515048501733599739904 rfl
  have hInt114 : (806956509550413570281855747162977512313414217530513349435227286439731175532973794682332505494989000527030858718308225538218998959720062260087055430360639039931855679 : Int) * 1099511627776 < ((791850320221 : Int)+1) * 1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394044445910839237052106779977016601870231525919514883262903420039242593337750879918110963373644677236556422721410497780369246770476246302104022484951498266400260095 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))))) + ((q11EdgeS004G017082P05LogK : Rat) * L2.lo))) = N3.frac (791850320221) 1099511627776 := root129_rdn_cert (791850320221 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((791850320223 : Int)-1) * 1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 < (806956509551405464216460593669809859694892788617470118113334073563002715523459553449426769544347903613985750513570140460383109004519487332355543048775983660534811841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696554468707676841013754994963578327612134845486770400598903885354033581616526250625253779001959671657818577606074478183438897868395011931453094970209978011789295615 rfl
  have hInt118 : (806956509551405464216460593669809859694892788617470118113334073563002715523459553449426769544347903613985750513570140460383109004519487332355543048775983660534811841 : Int) * 1099511627776 ≤ (791850320223 : Int) * 1120487095480191791605149888910690760304812174113054619538760852348380980295382928330300815861087421702252085238643019824958794413078690427174912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423932626772514950591394893947112432692677328626284218939856966994347398678856677705047036859127750044433507632568541641519896544683678495721817029790021988210704384 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))))) + ((q11EdgeS004G017082P05LogUp - q11EdgeS004G017082P05LogDown) / q11EdgeS004G017082P05LogDown)) + ((q11EdgeS004G017082P05LogK : Rat) * L2.hi))) = N3.frac (791850320223) 1099511627776 := root129_rup_cert (791850320223 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G017082P05LogPositive.lo = N3.frac (791850320221) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G017082P05LogPositive.hi = N3.frac (791850320223) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (791850320221 : Int) * 1099511627776 = (791850320221 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))))) + ((q11EdgeS004G017082P05LogK : Rat) * L2.lo))) = q11EdgeS004G017082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (791850320223 : Int) * 1099511627776 = (791850320223 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P05LogY * q11EdgeS004G017082P05LogP6) / ((1 : Rat) - (q11EdgeS004G017082P05LogY ^ 2))))) + ((q11EdgeS004G017082P05LogUp - q11EdgeS004G017082P05LogDown) / q11EdgeS004G017082P05LogDown)) + ((q11EdgeS004G017082P05LogK : Rat) * L2.hi))) = q11EdgeS004G017082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G017082P05LogValue : QI := ⟨((791850320221 : Rat) / 1099511627776), ((791850320223 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P05LogValue_exact : logI q11EdgeS004G017082P05LogArgument = q11EdgeS004G017082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082P05LogArgument q11EdgeS004G017082P05LogK q11EdgeS004G017082P05LogPositive q11EdgeS004G017082P05LogValue q11EdgeS004G017082P05LogK_exact q11EdgeS004G017082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P05LogArgument = N3.frac (64692406639617967313399647375802599992649) (31483391763239153777282151673842006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31483391763239153777282151673842006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31483391763239153777282151673842006249999 rfl
  have hInt7 : (0 : Int) * 31483391763239153777282151673842006250000 < (64692406639617967313399647375802599992649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64692406639617967313399647375802599992648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P05LogPositive.lo = N3.frac (791850320221) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G017082P05LogPositive.hi = N3.frac (791850320223) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082P05LogValue.lo = N3.frac (791850320221) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G017082P05LogValue.hi = N3.frac (791850320223) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (791850320221 : Int) * 1099511627776 = (791850320221 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G017082P05LogPositive.lo = q11EdgeS004G017082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (791850320223 : Int) * 1099511627776 = (791850320223 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082P05LogPositive.hi = q11EdgeS004G017082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082P05AtanMagnitude : Rat := ((217561773989700344093 : Rat) / 131754624731250000000)
def q11EdgeS004G017082P05AtanReduced : Rat := ((131754624731250000000 : Rat) / 217561773989700344093)
def q11EdgeS004G017082P05AtanRatio : Rat := ((45947475472799655907 : Rat) / 566878172710650688186)
def q11EdgeS004G017082P05AtanDown : Rat := ((89119295787 : Rat) / 1099511627776)
def q11EdgeS004G017082P05AtanUp : Rat := ((22279823947 : Rat) / 274877906944)
def q11EdgeS004G017082P05AtanIndex : Nat := 2
theorem q11EdgeS004G017082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082P05AtanArgument = q11EdgeS004G017082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082P05AtanArgument = N3.frac (217561773989700344093) (131754624731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131754624731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131754624731249999999 rfl
  have hInt5 : (0 : Int) * 131754624731250000000 ≤ (217561773989700344093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217561773989700344093 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082P05AtanMagnitude = N3.frac (217561773989700344093) (131754624731250000000) := rfl
  have hInt8 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217561773989700344093 : Int) * 131754624731250000000 = (217561773989700344093 : Int) * 131754624731250000000 := rfl
  have hBridge11 : q11EdgeS004G017082P05AtanArgument = q11EdgeS004G017082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082P05AtanMagnitude = q11EdgeS004G017082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G017082P05AtanMagnitude = N3.frac (217561773989700344093) (131754624731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131754624731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131754624731249999999 rfl
  have hInt5 : (1 : Int) * 131754624731250000000 < (217561773989700344093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85807149258450344092 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131754624731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131754624731250000000 * (217561773989700344093 : Int) = (131754624731250000000 : Int) * 1 * (217561773989700344093 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082P05AtanMagnitude) = N3.frac (131754624731250000000) (217561773989700344093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082P05AtanReduced = N3.frac (131754624731250000000) (217561773989700344093) := rfl
  have hInt14 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131754624731250000000 : Int) * 217561773989700344093 = (131754624731250000000 : Int) * 217561773989700344093 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082P05AtanMagnitude) = q11EdgeS004G017082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082P05AtanIndex_exact : atIdx q11EdgeS004G017082P05AtanReduced = q11EdgeS004G017082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G017082P05AtanReduced = N3.frac (131754624731250000000) (217561773989700344093) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (217561773989700344093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217561773989700344092 rfl
  have hInt12 : (1 : Int) * 217561773989700344093 ≤ (131754624731250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 836475223860299655907 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (217561773989700344093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217561773989700344092 rfl
  have hInt24 : (3 : Int) * 217561773989700344093 ≤ (131754624731250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401351675880898967721 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (217561773989700344093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217561773989700344092 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (131754624731250000000 : Int) * 8 < (5 : Int) * 217561773989700344093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33771872098501720464 rfl
  have hBridge37 : q11EdgeS004G017082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G017082P05AtanIndex]
theorem q11EdgeS004G017082P05AtanRatio_exact : (q11EdgeS004G017082P05AtanReduced - (q11EdgeS004G017082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082P05AtanReduced * ((q11EdgeS004G017082P05AtanIndex : Rat) / 4)) = q11EdgeS004G017082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G017082P05AtanReduced = N3.frac (131754624731250000000) (217561773989700344093) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G017082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G017082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (435123547979400688186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131754624731250000000 : Int) * 2 - (1 : Int) * 217561773989700344093) * (435123547979400688186 : Int) = (45947475472799655907 : Int) * 217561773989700344093 * 2 := rfl
  have hBridge16 : (q11EdgeS004G017082P05AtanReduced - ((q11EdgeS004G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (45947475472799655907) (435123547979400688186) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131754624731250000000 : Int) * (1 : Int) * (217561773989700344093 : Int) = (65877312365625000000 : Int) * 217561773989700344093 * 2 := rfl
  have hBridge22 : (q11EdgeS004G017082P05AtanReduced * ((q11EdgeS004G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (65877312365625000000) (217561773989700344093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 217561773989700344093 + (65877312365625000000 : Int) * 1) * (217561773989700344093 : Int) = (283439086355325344093 : Int) * 1 * 217561773989700344093 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082P05AtanReduced * ((q11EdgeS004G017082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (283439086355325344093) (217561773989700344093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (435123547979400688186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (217561773989700344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (566878172710650688186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283439086355325344093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (45947475472799655907 : Int) * 217561773989700344093 * (566878172710650688186 : Int) = (45947475472799655907 : Int) * 435123547979400688186 * (283439086355325344093 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P05AtanReduced - ((q11EdgeS004G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P05AtanReduced * ((q11EdgeS004G017082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (45947475472799655907) (566878172710650688186) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082P05AtanRatio = N3.frac (45947475472799655907) (566878172710650688186) := rfl
  have hInt35 : (566878172710650688186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (566878172710650688186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (45947475472799655907 : Int) * 566878172710650688186 = (45947475472799655907 : Int) * 566878172710650688186 := rfl
  have hBridge38 : ((q11EdgeS004G017082P05AtanReduced - ((q11EdgeS004G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P05AtanReduced * ((q11EdgeS004G017082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082P05AtanDown_exact : rdn q11EdgeS004G017082P05AtanRatio = q11EdgeS004G017082P05AtanDown := by
  have hBridge1 : q11EdgeS004G017082P05AtanRatio = N3.frac (45947475472799655907) (566878172710650688186) := rfl
  have hInt2 : 0 < (566878172710650688186 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89119295787 : Int) * 566878172710650688186 ≤ (45947475472799655907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301234632555023200450 rfl
  have hInt4 : (45947475472799655907 : Int) * 1099511627776 < ((89119295787 : Int)+1) * 566878172710650688186 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265643540155627487735 rfl
  have hBridge5 : (rdn q11EdgeS004G017082P05AtanRatio) = N3.frac (89119295787) 1099511627776 := root129_rdn_cert (89119295787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89119295787 : Int) * 1099511627776 = (89119295787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082P05AtanRatio) = q11EdgeS004G017082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082P05AtanUp_exact : rup q11EdgeS004G017082P05AtanRatio = q11EdgeS004G017082P05AtanUp := by
  have hBridge1 : q11EdgeS004G017082P05AtanRatio = N3.frac (45947475472799655907) (566878172710650688186) := rfl
  have hInt2 : 0 < (566878172710650688186 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89119295788 : Int)-1) * 566878172710650688186 < (45947475472799655907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301234632555023200449 rfl
  have hInt4 : (45947475472799655907 : Int) * 1099511627776 ≤ (89119295788 : Int) * 566878172710650688186 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265643540155627487736 rfl
  have hBridge5 : (rup q11EdgeS004G017082P05AtanRatio) = N3.frac (89119295788) 1099511627776 := root129_rup_cert (89119295788 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P05AtanUp = N3.frac (22279823947) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89119295788 : Int) * 274877906944 = (22279823947 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082P05AtanRatio) = q11EdgeS004G017082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082P05AtanH0 : Rat := ((991997628713422040983564012669314554322596205182128954909359178161439831903911420502341464401089594753277780203281534599957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G017082P05AtanH1 : Rat := ((819128580219789617833403899590336246386142736570380506141606556894781180796855760667711279123529161 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G017082P05AtanH2 : Rat := ((135412050074271062523129500280417933556235423081207126008157601693114651557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G017082P05AtanH3 : Rat := ((15994812631429598824724279552391570379371431190231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G017082P05AtanH4 : Rat := ((13226703775826783758223615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G017082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P05AtanP1 : Rat := ((7942248881570795949369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G017082P05AtanP2 : Rat := ((63079317296812559141636353827994058011498161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G017082P05AtanP3 : Rat := ((500991637250858911511390159152198656035883820007371794125992610409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G017082P05AtanP4 : Rat := ((3979000270631956103450750187887779593140945401335242230820221282841847971986883706381921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G017082P05AtanP5 : Rat := ((31602210449196547762487716232020962157628969166737234004577190505201661194187318147141565223280467041292957849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G017082P05AtanP6 : Rat := ((250992620595296202531189193443380551776829102549974949275472948507865465444734706192658126269405516263129383914788945369674055147281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G017082P05AtanH6_exact : hsum (-q11EdgeS004G017082P05AtanDown ^ 2) 6 0 = q11EdgeS004G017082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge8 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (-7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082P05AtanH5_exact : hsum (-q11EdgeS004G017082P05AtanDown ^ 2) 5 1 = q11EdgeS004G017082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge8 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (-7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7942248881570795949369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH6)) = q11EdgeS004G017082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P05AtanDown ^ 2) 5 0 q11EdgeS004G017082P05AtanH6 q11EdgeS004G017082P05AtanH5 q11EdgeS004G017082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2fb1eb94e80146a9 : q11EdgeS004G017082P05AtanH4 = N3.frac (13226703775826783758223615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanH4_exact : hsum (-q11EdgeS004G017082P05AtanDown ^ 2) 4 2 = q11EdgeS004G017082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge8 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (-7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P05AtanH4 = N3.frac (13226703775826783758223615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2fb1eb94e80146a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7942248881570795949369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7942248881570795949369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH5) = N3.frac (-7942248881570795949369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7942248881570795949369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13226703775826783758223615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH5)) = N3.frac (13226703775826783758223615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13226703775826783758223615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13226703775826783758223615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH5)) = q11EdgeS004G017082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P05AtanDown ^ 2) 4 1 q11EdgeS004G017082P05AtanH5 q11EdgeS004G017082P05AtanH4 q11EdgeS004G017082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_674960a8a8bf53eb : q11EdgeS004G017082P05AtanH3 = N3.frac (15994812631429598824724279552391570379371431190231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanH3_exact : hsum (-q11EdgeS004G017082P05AtanDown ^ 2) 3 3 = q11EdgeS004G017082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge8 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (-7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P05AtanH3 = N3.frac (15994812631429598824724279552391570379371431190231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_674960a8a8bf53eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P05AtanH4 = N3.frac (13226703775826783758223615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2fb1eb94e80146a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7942248881570795949369 : Int) * (13226703775826783758223615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11672197030047610788036229641077548120546683215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH4) = N3.frac (-11672197030047610788036229641077548120546683215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11672197030047610788036229641077548120546683215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15994812631429598824724279552391570379371431190231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH4)) = N3.frac (15994812631429598824724279552391570379371431190231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15994812631429598824724279552391570379371431190231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15994812631429598824724279552391570379371431190231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH4)) = q11EdgeS004G017082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P05AtanDown ^ 2) 3 2 q11EdgeS004G017082P05AtanH4 q11EdgeS004G017082P05AtanH3 q11EdgeS004G017082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0da7e6bbdd733390 : q11EdgeS004G017082P05AtanH2 = N3.frac (135412050074271062523129500280417933556235423081207126008157601693114651557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanH2_exact : hsum (-q11EdgeS004G017082P05AtanDown ^ 2) 2 4 = q11EdgeS004G017082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge8 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (-7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P05AtanH2 = N3.frac (135412050074271062523129500280417933556235423081207126008157601693114651557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0da7e6bbdd733390
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P05AtanH3 = N3.frac (15994812631429598824724279552391570379371431190231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_674960a8a8bf53eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7942248881570795949369 : Int) * (15994812631429598824724279552391570379371431190231 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-127034782732906170956881455357358432496167395643106753441215161283414239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH3) = N3.frac (-127034782732906170956881455357358432496167395643106753441215161283414239) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-127034782732906170956881455357358432496167395643106753441215161283414239 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135412050074271062523129500280417933556235423081207126008157601693114651557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH3)) = N3.frac (135412050074271062523129500280417933556235423081207126008157601693114651557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135412050074271062523129500280417933556235423081207126008157601693114651557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135412050074271062523129500280417933556235423081207126008157601693114651557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH3)) = q11EdgeS004G017082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P05AtanDown ^ 2) 2 3 q11EdgeS004G017082P05AtanH3 q11EdgeS004G017082P05AtanH2 q11EdgeS004G017082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bdbf00be1dbe80a7 : q11EdgeS004G017082P05AtanH1 = N3.frac (819128580219789617833403899590336246386142736570380506141606556894781180796855760667711279123529161) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanH1_exact : hsum (-q11EdgeS004G017082P05AtanDown ^ 2) 1 5 = q11EdgeS004G017082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge8 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (-7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P05AtanH1 = N3.frac (819128580219789617833403899590336246386142736570380506141606556894781180796855760667711279123529161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdbf00be1dbe80a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P05AtanH2 = N3.frac (135412050074271062523129500280417933556235423081207126008157601693114651557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0da7e6bbdd733390
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7942248881570795949369 : Int) * (135412050074271062523129500280417933556235423081207126008157601693114651557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1075476203253587962893152428313772578632834845643603429334820705591137876230283697043041449017533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH2) = N3.frac (-1075476203253587962893152428313772578632834845643603429334820705591137876230283697043041449017533) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1075476203253587962893152428313772578632834845643603429334820705591137876230283697043041449017533 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819128580219789617833403899590336246386142736570380506141606556894781180796855760667711279123529161 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH2)) = N3.frac (819128580219789617833403899590336246386142736570380506141606556894781180796855760667711279123529161) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819128580219789617833403899590336246386142736570380506141606556894781180796855760667711279123529161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819128580219789617833403899590336246386142736570380506141606556894781180796855760667711279123529161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH2)) = q11EdgeS004G017082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P05AtanDown ^ 2) 1 4 q11EdgeS004G017082P05AtanH2 q11EdgeS004G017082P05AtanH1 q11EdgeS004G017082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1417d1d1daed0602 : q11EdgeS004G017082P05AtanH0 = N3.frac (991997628713422040983564012669314554322596205182128954909359178161439831903911420502341464401089594753277780203281534599957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanH0_exact : hsum (-q11EdgeS004G017082P05AtanDown ^ 2) 0 6 = q11EdgeS004G017082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge8 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (-7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P05AtanH0 = N3.frac (991997628713422040983564012669314554322596205182128954909359178161439831903911420502341464401089594753277780203281534599957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1417d1d1daed0602
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P05AtanH1 = N3.frac (819128580219789617833403899590336246386142736570380506141606556894781180796855760667711279123529161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdbf00be1dbe80a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7942248881570795949369 : Int) * (819128580219789617833403899590336246386142736570380506141606556894781180796855760667711279123529161 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2168574350037766033964868551845017294340525057122097530444674106709502572572439430071996611763470349544941006226250349803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH1) = N3.frac (-2168574350037766033964868551845017294340525057122097530444674106709502572572439430071996611763470349544941006226250349803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2168574350037766033964868551845017294340525057122097530444674106709502572572439430071996611763470349544941006226250349803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991997628713422040983564012669314554322596205182128954909359178161439831903911420502341464401089594753277780203281534599957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH1)) = N3.frac (991997628713422040983564012669314554322596205182128954909359178161439831903911420502341464401089594753277780203281534599957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991997628713422040983564012669314554322596205182128954909359178161439831903911420502341464401089594753277780203281534599957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991997628713422040983564012669314554322596205182128954909359178161439831903911420502341464401089594753277780203281534599957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P05AtanDown ^ 2)) * q11EdgeS004G017082P05AtanH1)) = q11EdgeS004G017082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P05AtanDown ^ 2) 0 5 q11EdgeS004G017082P05AtanH1 q11EdgeS004G017082P05AtanH0 q11EdgeS004G017082P05AtanH1_exact hBridge33
theorem q11EdgeS004G017082P05AtanP0_exact : (q11EdgeS004G017082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_197b111fed8f8ed8 : q11EdgeS004G017082P05AtanP1 = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanP1_exact : (q11EdgeS004G017082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G017082P05AtanP1 = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_197b111fed8f8ed8
  have hBridge2 : q11EdgeS004G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge10 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7942248881570795949369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P05AtanP0 * (q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7942248881570795949369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7942248881570795949369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P05AtanP0 * (q11EdgeS004G017082P05AtanDown ^ 2)) = q11EdgeS004G017082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05AtanDown ^ 2) 0 q11EdgeS004G017082P05AtanP0 q11EdgeS004G017082P05AtanP1 q11EdgeS004G017082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa869240c2fd7898 : q11EdgeS004G017082P05AtanP2 = N3.frac (63079317296812559141636353827994058011498161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanP2_exact : (q11EdgeS004G017082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G017082P05AtanP2 = N3.frac (63079317296812559141636353827994058011498161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa869240c2fd7898
  have hBridge2 : q11EdgeS004G017082P05AtanP1 = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_197b111fed8f8ed8
  have hBridge3 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge10 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7942248881570795949369 : Int) * (7942248881570795949369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63079317296812559141636353827994058011498161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P05AtanP1 * (q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (63079317296812559141636353827994058011498161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63079317296812559141636353827994058011498161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63079317296812559141636353827994058011498161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P05AtanP1 * (q11EdgeS004G017082P05AtanDown ^ 2)) = q11EdgeS004G017082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05AtanDown ^ 2) 1 q11EdgeS004G017082P05AtanP1 q11EdgeS004G017082P05AtanP2 q11EdgeS004G017082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac2e0933ea5eeb37 : q11EdgeS004G017082P05AtanP3 = N3.frac (500991637250858911511390159152198656035883820007371794125992610409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanP3_exact : (q11EdgeS004G017082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G017082P05AtanP3 = N3.frac (500991637250858911511390159152198656035883820007371794125992610409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac2e0933ea5eeb37
  have hBridge2 : q11EdgeS004G017082P05AtanP2 = N3.frac (63079317296812559141636353827994058011498161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa869240c2fd7898
  have hBridge3 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge10 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63079317296812559141636353827994058011498161 : Int) * (7942248881570795949369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (500991637250858911511390159152198656035883820007371794125992610409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P05AtanP2 * (q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (500991637250858911511390159152198656035883820007371794125992610409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (500991637250858911511390159152198656035883820007371794125992610409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (500991637250858911511390159152198656035883820007371794125992610409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P05AtanP2 * (q11EdgeS004G017082P05AtanDown ^ 2)) = q11EdgeS004G017082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05AtanDown ^ 2) 2 q11EdgeS004G017082P05AtanP2 q11EdgeS004G017082P05AtanP3 q11EdgeS004G017082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e44a8d12ec247d86 : q11EdgeS004G017082P05AtanP4 = N3.frac (3979000270631956103450750187887779593140945401335242230820221282841847971986883706381921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanP4_exact : (q11EdgeS004G017082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G017082P05AtanP4 = N3.frac (3979000270631956103450750187887779593140945401335242230820221282841847971986883706381921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e44a8d12ec247d86
  have hBridge2 : q11EdgeS004G017082P05AtanP3 = N3.frac (500991637250858911511390159152198656035883820007371794125992610409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac2e0933ea5eeb37
  have hBridge3 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge10 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (500991637250858911511390159152198656035883820007371794125992610409 : Int) * (7942248881570795949369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3979000270631956103450750187887779593140945401335242230820221282841847971986883706381921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P05AtanP3 * (q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (3979000270631956103450750187887779593140945401335242230820221282841847971986883706381921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3979000270631956103450750187887779593140945401335242230820221282841847971986883706381921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3979000270631956103450750187887779593140945401335242230820221282841847971986883706381921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P05AtanP3 * (q11EdgeS004G017082P05AtanDown ^ 2)) = q11EdgeS004G017082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05AtanDown ^ 2) 3 q11EdgeS004G017082P05AtanP3 q11EdgeS004G017082P05AtanP4 q11EdgeS004G017082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d619cf8126d2821c : q11EdgeS004G017082P05AtanP5 = N3.frac (31602210449196547762487716232020962157628969166737234004577190505201661194187318147141565223280467041292957849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanP5_exact : (q11EdgeS004G017082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G017082P05AtanP5 = N3.frac (31602210449196547762487716232020962157628969166737234004577190505201661194187318147141565223280467041292957849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d619cf8126d2821c
  have hBridge2 : q11EdgeS004G017082P05AtanP4 = N3.frac (3979000270631956103450750187887779593140945401335242230820221282841847971986883706381921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e44a8d12ec247d86
  have hBridge3 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge10 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3979000270631956103450750187887779593140945401335242230820221282841847971986883706381921 : Int) * (7942248881570795949369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (31602210449196547762487716232020962157628969166737234004577190505201661194187318147141565223280467041292957849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P05AtanP4 * (q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (31602210449196547762487716232020962157628969166737234004577190505201661194187318147141565223280467041292957849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31602210449196547762487716232020962157628969166737234004577190505201661194187318147141565223280467041292957849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (31602210449196547762487716232020962157628969166737234004577190505201661194187318147141565223280467041292957849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P05AtanP4 * (q11EdgeS004G017082P05AtanDown ^ 2)) = q11EdgeS004G017082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05AtanDown ^ 2) 4 q11EdgeS004G017082P05AtanP4 q11EdgeS004G017082P05AtanP5 q11EdgeS004G017082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66940a92294ecd99 : q11EdgeS004G017082P05AtanP6 = N3.frac (250992620595296202531189193443380551776829102549974949275472948507865465444734706192658126269405516263129383914788945369674055147281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanP6_exact : (q11EdgeS004G017082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G017082P05AtanP6 = N3.frac (250992620595296202531189193443380551776829102549974949275472948507865465444734706192658126269405516263129383914788945369674055147281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66940a92294ecd99
  have hBridge2 : q11EdgeS004G017082P05AtanP5 = N3.frac (31602210449196547762487716232020962157628969166737234004577190505201661194187318147141565223280467041292957849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d619cf8126d2821c
  have hBridge3 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89119295787 : Int) * (89119295787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7942248881570795949369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P05AtanDown ^ 2) = (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanDown) := pow_two q11EdgeS004G017082P05AtanDown
  have hBridge10 : (q11EdgeS004G017082P05AtanDown ^ 2) = N3.frac (7942248881570795949369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31602210449196547762487716232020962157628969166737234004577190505201661194187318147141565223280467041292957849 : Int) * (7942248881570795949369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (250992620595296202531189193443380551776829102549974949275472948507865465444734706192658126269405516263129383914788945369674055147281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P05AtanP5 * (q11EdgeS004G017082P05AtanDown ^ 2)) = N3.frac (250992620595296202531189193443380551776829102549974949275472948507865465444734706192658126269405516263129383914788945369674055147281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250992620595296202531189193443380551776829102549974949275472948507865465444734706192658126269405516263129383914788945369674055147281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (250992620595296202531189193443380551776829102549974949275472948507865465444734706192658126269405516263129383914788945369674055147281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P05AtanP5 * (q11EdgeS004G017082P05AtanDown ^ 2)) = q11EdgeS004G017082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P05AtanDown ^ 2) 5 q11EdgeS004G017082P05AtanP5 q11EdgeS004G017082P05AtanP6 q11EdgeS004G017082P05AtanP5_exact hBridge19
def q11EdgeS004G017082P05AtanSeries : QI := ⟨((1389393892666215468803215912936267834176456032972883230877891006733484751605712635118083945937566222983893998819310061136641811225686380746190656642774831212197 : Rat) / (5005 * 2 ^ 520)), ((1389393892681857043877455747636459304590594801049326836507855575093094351508820260572564321105901209620652110840655422442099713303418177744424441230404423506267 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G017082P05AtanShifted : QI := ⟨((892111641283456258757410022049511803242583068969730022144975561378576799124813467057022403492766878681129979488076617986461760567999542426808587813647608806962112436255806357 : Rat) / (477313995361328125 * 2 ^ 520)), ((178422328256989591120138525078784126418968750307201024420987706616959451272604395496157368366872841772206121659068964560451695567903439709526140215214394258859672672374576559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G017082P05AtanPositive : QI := ⟨((336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G017082P05AtanValue : QI := ⟨((282099497247 : Rat) / 274877906944), ((564198994495 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_824a60fb9a580536 : q11EdgeS004G017082P05AtanSeries.lo = N3.frac (1389393892666215468803215912936267834176456032972883230877891006733484751605712635118083945937566222983893998819310061136641811225686380746190656642774831212197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7cc875f9c708c23c : q11EdgeS004G017082P05AtanSeries.hi = N3.frac (1389393892681857043877455747636459304590594801049326836507855575093094351508820260572564321105901209620652110840655422442099713303418177744424441230404423506267) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanSeries_exact : atser q11EdgeS004G017082P05AtanRatio = q11EdgeS004G017082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082P05AtanRatio q11EdgeS004G017082P05AtanDown q11EdgeS004G017082P05AtanUp q11EdgeS004G017082P05AtanH0 q11EdgeS004G017082P05AtanP6 q11EdgeS004G017082P05AtanSeries
    q11EdgeS004G017082P05AtanDown_exact q11EdgeS004G017082P05AtanUp_exact q11EdgeS004G017082P05AtanH0_exact q11EdgeS004G017082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P05AtanDown = N3.frac (89119295787) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082P05AtanUp = N3.frac (22279823947) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G017082P05AtanH0 = N3.frac (991997628713422040983564012669314554322596205182128954909359178161439831903911420502341464401089594753277780203281534599957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1417d1d1daed0602
  have hBridge7 : q11EdgeS004G017082P05AtanP6 = N3.frac (250992620595296202531189193443380551776829102549974949275472948507865465444734706192658126269405516263129383914788945369674055147281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66940a92294ecd99
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (89119295787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89119295787 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G017082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (89119295787 : Int) * (991997628713422040983564012669314554322596205182128954909359178161439831903911420502341464401089594753277780203281534599957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (88406130093314063127379477650525259185219530627389892538944366373192587217248241245995505092035434399905325781711020070048842600481159 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanH0) = N3.frac (88406130093314063127379477650525259185219530627389892538944366373192587217248241245995505092035434399905325781711020070048842600481159) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (89119295787 : Int) * (250992620595296202531189193443380551776829102549974949275472948507865465444734706192658126269405516263129383914788945369674055147281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22368285595186470294254907823338592431002501203100973453921195042389482710971739782928040162772345052503266487353156026077766180450285287805147 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanP6) = N3.frac (22368285595186470294254907823338592431002501203100973453921195042389482710971739782928040162772345052503266487353156026077766180450285287805147) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22368285595186470294254907823338592431002501203100973453921195042389482710971739782928040162772345052503266487353156026077766180450285287805147 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22368285595186470294254907823338592431002501203100973453921195042389482710971739782928040162772345052503266487353156026077766180450285287805147 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanP6) / (13 : Rat)) = N3.frac (22368285595186470294254907823338592431002501203100973453921195042389482710971739782928040162772345052503266487353156026077766180450285287805147) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((88406130093314063127379477650525259185219530627389892538944366373192587217248241245995505092035434399905325781711020070048842600481159 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22368285595186470294254907823338592431002501203100973453921195042389482710971739782928040162772345052503266487353156026077766180450285287805147 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1389393892666215468803215912936267834176456032972883230877891006733484751605712635118083945937566222983893998819310061136641811225686380746190656642774831212197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanH0) - ((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanP6) / (13 : Rat))) = N3.frac (1389393892666215468803215912936267834176456032972883230877891006733484751605712635118083945937566222983893998819310061136641811225686380746190656642774831212197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((88406130093314063127379477650525259185219530627389892538944366373192587217248241245995505092035434399905325781711020070048842600481159 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22368285595186470294254907823338592431002501203100973453921195042389482710971739782928040162772345052503266487353156026077766180450285287805147 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1389393892666232692383124206518394410455480003689055102803817394483044270925895275019771394177199077574819333525000488651837073155826460626149603362446441175387 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanH0) + ((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanP6) / (13 : Rat))) = N3.frac (1389393892666232692383124206518394410455480003689055102803817394483044270925895275019771394177199077574819333525000488651837073155826460626149603362446441175387) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22279823947 : Int) * 1099511627776 - (89119295787 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G017082P05AtanUp - q11EdgeS004G017082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1389393892666232692383124206518394410455480003689055102803817394483044270925895275019771394177199077574819333525000488651837073155826460626149603362446441175387 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1389393892681857043877455747636459304590594801049326836507855575093094351508820260572564321105901209620652110840655422442099713303418177744424441230404423506267 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanH0) + ((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P05AtanUp - q11EdgeS004G017082P05AtanDown)) = N3.frac (1389393892681857043877455747636459304590594801049326836507855575093094351508820260572564321105901209620652110840655422442099713303418177744424441230404423506267) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G017082P05AtanSeries.lo = N3.frac (1389393892666215468803215912936267834176456032972883230877891006733484751605712635118083945937566222983893998819310061136641811225686380746190656642774831212197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_824a60fb9a580536
  have hBridge52 : q11EdgeS004G017082P05AtanSeries.hi = N3.frac (1389393892681857043877455747636459304590594801049326836507855575093094351508820260572564321105901209620652110840655422442099713303418177744424441230404423506267) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cc875f9c708c23c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1389393892666215468803215912936267834176456032972883230877891006733484751605712635118083945937566222983893998819310061136641811225686380746190656642774831212197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1389393892666215468803215912936267834176456032972883230877891006733484751605712635118083945937566222983893998819310061136641811225686380746190656642774831212197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanH0) - ((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanP6) / (13 : Rat))) = q11EdgeS004G017082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1389393892681857043877455747636459304590594801049326836507855575093094351508820260572564321105901209620652110840655422442099713303418177744424441230404423506267 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1389393892681857043877455747636459304590594801049326836507855575093094351508820260572564321105901209620652110840655422442099713303418177744424441230404423506267 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanH0) + ((q11EdgeS004G017082P05AtanDown * q11EdgeS004G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P05AtanUp - q11EdgeS004G017082P05AtanDown)) = q11EdgeS004G017082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_04d7c0ccda3447e3 : q11EdgeS004G017082P05AtanShifted.lo = N3.frac (892111641283456258757410022049511803242583068969730022144975561378576799124813467057022403492766878681129979488076617986461760567999542426808587813647608806962112436255806357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc4298bfdb3285af : q11EdgeS004G017082P05AtanShifted.hi = N3.frac (178422328256989591120138525078784126418968750307201024420987706616959451272604395496157368366872841772206121659068964560451695567903439709526140215214394258859672672374576559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanShifted_exact : atanS q11EdgeS004G017082P05AtanReduced = q11EdgeS004G017082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082P05AtanReduced q11EdgeS004G017082P05AtanRatio q11EdgeS004G017082P05AtanIndex q11EdgeS004G017082P05AtanSeries q11EdgeS004G017082P05AtanShifted
    q11EdgeS004G017082P05AtanIndex_exact q11EdgeS004G017082P05AtanRatio_exact q11EdgeS004G017082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082P05AtanSeries.lo = N3.frac (1389393892666215468803215912936267834176456032972883230877891006733484751605712635118083945937566222983893998819310061136641811225686380746190656642774831212197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_824a60fb9a580536
  have hBridge9 : q11EdgeS004G017082P05AtanSeries.hi = N3.frac (1389393892681857043877455747636459304590594801049326836507855575093094351508820260572564321105901209620652110840655422442099713303418177744424441230404423506267) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cc875f9c708c23c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1389393892666215468803215912936267834176456032972883230877891006733484751605712635118083945937566222983893998819310061136641811225686380746190656642774831212197 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (892111641283456258757410022049511803242583068969730022144975561378576799124813467057022403492766878681129979488076617986461760567999542426808587813647608806962112436255806357 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G017082P05AtanSeries.lo) = N3.frac (892111641283456258757410022049511803242583068969730022144975561378576799124813467057022403492766878681129979488076617986461760567999542426808587813647608806962112436255806357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1389393892681857043877455747636459304590594801049326836507855575093094351508820260572564321105901209620652110840655422442099713303418177744424441230404423506267 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (178422328256989591120138525078784126418968750307201024420987706616959451272604395496157368366872841772206121659068964560451695567903439709526140215214394258859672672374576559 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G017082P05AtanSeries.hi) = N3.frac (178422328256989591120138525078784126418968750307201024420987706616959451272604395496157368366872841772206121659068964560451695567903439709526140215214394258859672672374576559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082P05AtanShifted.lo = N3.frac (892111641283456258757410022049511803242583068969730022144975561378576799124813467057022403492766878681129979488076617986461760567999542426808587813647608806962112436255806357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04d7c0ccda3447e3
  have hBridge21 : q11EdgeS004G017082P05AtanShifted.hi = N3.frac (178422328256989591120138525078784126418968750307201024420987706616959451272604395496157368366872841772206121659068964560451695567903439709526140215214394258859672672374576559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc4298bfdb3285af
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (892111641283456258757410022049511803242583068969730022144975561378576799124813467057022403492766878681129979488076617986461760567999542426808587813647608806962112436255806357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (892111641283456258757410022049511803242583068969730022144975561378576799124813467057022403492766878681129979488076617986461760567999542426808587813647608806962112436255806357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G017082P05AtanSeries.lo) = q11EdgeS004G017082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (178422328256989591120138525078784126418968750307201024420987706616959451272604395496157368366872841772206121659068964560451695567903439709526140215214394258859672672374576559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (178422328256989591120138525078784126418968750307201024420987706616959451272604395496157368366872841772206121659068964560451695567903439709526140215214394258859672672374576559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G017082P05AtanSeries.hi) = q11EdgeS004G017082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_716e42779e40662b : q11EdgeS004G017082P05AtanPositive.lo = N3.frac (336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf9ad3b7d95658b2 : q11EdgeS004G017082P05AtanPositive.hi = N3.frac (1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P05AtanPositive_exact : atanP q11EdgeS004G017082P05AtanMagnitude = q11EdgeS004G017082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082P05AtanMagnitude q11EdgeS004G017082P05AtanReduced q11EdgeS004G017082P05AtanShifted q11EdgeS004G017082P05AtanPositive
    q11EdgeS004G017082P05AtanReduced_exact q11EdgeS004G017082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P05AtanMagnitude = N3.frac (217561773989700344093) (131754624731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131754624731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131754624731249999999 rfl
  have hInt7 : (1 : Int) * 131754624731250000000 < (217561773989700344093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85807149258450344092 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082P05AtanShifted.lo = N3.frac (892111641283456258757410022049511803242583068969730022144975561378576799124813467057022403492766878681129979488076617986461760567999542426808587813647608806962112436255806357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04d7c0ccda3447e3
  have hBridge24 : q11EdgeS004G017082P05AtanShifted.hi = N3.frac (178422328256989591120138525078784126418968750307201024420987706616959451272604395496157368366872841772206121659068964560451695567903439709526140215214394258859672672374576559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc4298bfdb3285af
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (178422328256989591120138525078784126418968750307201024420987706616959451272604395496157368366872841772206121659068964560451695567903439709526140215214394258859672672374576559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P05AtanShifted.hi) = N3.frac (336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (892111641283456258757410022049511803242583068969730022144975561378576799124813467057022403492766878681129979488076617986461760567999542426808587813647608806962112436255806357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P05AtanShifted.lo) = N3.frac (1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082P05AtanPositive.lo = N3.frac (336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_716e42779e40662b
  have hBridge46 : q11EdgeS004G017082P05AtanPositive.hi = N3.frac (1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf9ad3b7d95658b2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P05AtanShifted.hi) = q11EdgeS004G017082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P05AtanShifted.lo) = q11EdgeS004G017082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082P05AtanValue_exact : atanI q11EdgeS004G017082P05AtanArgument = q11EdgeS004G017082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082P05AtanArgument q11EdgeS004G017082P05AtanMagnitude q11EdgeS004G017082P05AtanPositive q11EdgeS004G017082P05AtanValue
    q11EdgeS004G017082P05AtanMagnitude_exact q11EdgeS004G017082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P05AtanArgument = N3.frac (217561773989700344093) (131754624731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131754624731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131754624731249999999 rfl
  have hInt7 : (0 : Int) * 131754624731250000000 ≤ (217561773989700344093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217561773989700344093 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P05AtanPositive.lo = N3.frac (336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_716e42779e40662b
  have hBridge10 : q11EdgeS004G017082P05AtanPositive.hi = N3.frac (1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf9ad3b7d95658b2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1128397988988 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 310295317099112720368174299874708268507680909556726313682182772992402923636318475058371988201881776907419894787885081409124696369077009457011251011120290523786796942925758464 rfl
  have hInt13 : (336274849042132562879260777762669172623907534446841787976518567309098707709277863450700541582013543816386696696438881981997842553423940188409499162088160055439992210562001489 : Int) * 1099511627776 < ((1128397988988 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17371082751291080820145988777734406629204959252184471745094692954020069383789447885443348039941229223383862293283681698897951011166118387626934600576247076213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G017082P05AtanPositive.lo) = N3.frac (1128397988988) 1099511627776 := root129_rdn_cert (1128397988988 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1128397988990 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1553282619556345986968642174272962965171271043192210721507650637391252987579452751629168414217284605268491441373734100117450520310163837209413569504667253489444454360204443647 rfl
  have hInt17 : (1681374245212154511247778152154014787001506362016795106720977954971936765420279764325927721077167747335429495695508189879056023965666576140570175257371240960652166618719497323 : Int) * 1099511627776 ≤ (1128397988990 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85049379695673018972959268989250410513158300852343205628736692340861977521086863089908266991830425385527344032109715422662716591051802013777358553815434510555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G017082P05AtanPositive.hi) = N3.frac (1128397988990) 1099511627776 := root129_rup_cert (1128397988990 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082P05AtanValue.lo = N3.frac (282099497247) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G017082P05AtanValue.hi = N3.frac (564198994495) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128397988988 : Int) * 274877906944 = (282099497247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082P05AtanPositive.lo) = q11EdgeS004G017082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1128397988990 : Int) * 549755813888 = (564198994495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082P05AtanPositive.hi) = q11EdgeS004G017082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082P05 : EV := ⟨⟨((-3101031093 : Rat) / 137438953472), ((-6202062185 : Rat) / 274877906944)⟩, ⟨((791850320221 : Rat) / 2199023255552), ((791850320223 : Rat) / 2199023255552)⟩, ⟨((282099497247 : Rat) / 274877906944), ((564198994495 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G017082P05AtU_exact : edge q11EdgeS004G017082P05U q11EdgeS004G017082Y = q11EdgeS004G017082P05 := by
  refine q11Edge082_exact q11EdgeS004G017082P05U q11EdgeS004G017082Y q11EdgeS004G017082P05LogArgument q11EdgeS004G017082P05AtanArgument q11EdgeS004G017082P05LogValue q11EdgeS004G017082P05AtanValue q11EdgeS004G017082P05
    q11EdgeS004G017082P05LogArgument_exact q11EdgeS004G017082P05AtanArgument_exact q11EdgeS004G017082P05LogValue_exact q11EdgeS004G017082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P05U = N3.frac (217561773989700344093) (177435598917576722500) := rfl
  have hBridge5 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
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
  have hInt17 : 0 < (177435598917576722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177435598917576722499 rfl
  have hInt18 : (0 : Int) * 177435598917576722500 ≤ (217561773989700344093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217561773989700344093 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082P05LogValue.lo = N3.frac (791850320221) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G017082P05LogValue.hi = N3.frac (791850320223) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (791850320221 : Int) * (2199023255552 : Int) = (791850320221 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.lo) = N3.frac (791850320221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (791850320223 : Int) * (2199023255552 : Int) = (791850320223 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.hi) = N3.frac (791850320223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082P05AtanValue.lo = N3.frac (282099497247) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G017082P05AtanValue.hi = N3.frac (564198994495) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((791850320221 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1407172935331 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1407172935331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (217561773989700344093 : Int) * (-1407172935331 : Int) * (390185008382548491626684088320000 : Int) = (-306147040120906240158447536849783 : Int) * 177435598917576722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.lo) - (1 : Rat))) = N3.frac (-306147040120906240158447536849783) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (609664075597732018166693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (282099497247 : Int) * (609664075597732018166693888 : Int) = (464598917458159718623359375 : Int) * 70974239567030689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082P05AtanValue.lo) = N3.frac (464598917458159718623359375) (609664075597732018166693888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (609664075597732018166693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-306147040120906240158447536849783 : Int) * 609664075597732018166693888 + (464598917458159718623359375 : Int) * 390185008382548491626684088320000) * (390185008382548491626684088320000 : Int) = (-8803732947684020239497536849783 : Int) * 390185008382548491626684088320000 * 609664075597732018166693888 := rfl
  have hBridge57 : ((q11EdgeS004G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P05AtanValue.lo)) = N3.frac (-8803732947684020239497536849783) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((791850320223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1407172935329 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1407172935329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (177435598917576722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (217561773989700344093 : Int) * (-1407172935329 : Int) * (390185008382548491626684088320000 : Int) = (-306147040120471116610468136161597 : Int) * 177435598917576722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.hi) - (1 : Rat))) = N3.frac (-306147040120471116610468136161597) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (564198994495 : Int) * (1219328151195464036333387776 : Int) = (929197834917966370055859375 : Int) * 70974239567030689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082P05AtanValue.hi) = N3.frac (929197834917966370055859375) (1219328151195464036333387776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-306147040120471116610468136161597 : Int) * 1219328151195464036333387776 + (929197834917966370055859375 : Int) * 390185008382548491626684088320000) * (390185008382548491626684088320000 : Int) = (-8803732946721878192593136161597 : Int) * 390185008382548491626684088320000 * 1219328151195464036333387776 := rfl
  have hBridge77 : ((q11EdgeS004G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P05AtanValue.hi)) = N3.frac (-8803732946721878192593136161597) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (390185008382548491626684088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-24808248744 : Int) * 390185008382548491626684088320000 ≤ (-8803732947684020239497536849783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320728346083113940901975547707392 rfl
  have hInt80 : (-8803732947684020239497536849783 : Int) * 1099511627776 < ((-24808248744 : Int)+1) * 390185008382548491626684088320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69456662299434550724708540612607 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P05AtanValue.lo))) = N3.frac (-24808248744) 1099511627776 := root129_rdn_cert (-24808248744 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (390185008382548491626684088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-24808248740 : Int)-1) * 390185008382548491626684088320000 < (-8803732946721878192593136161597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208059689079058608547046755401727 rfl
  have hInt84 : (-8803732946721878192593136161597 : Int) * 1099511627776 ≤ (-24808248740 : Int) * 390185008382548491626684088320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182125319303489883079637332918272 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P05AtanValue.hi))) = N3.frac (-24808248740) 1099511627776 := root129_rup_cert (-24808248740 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082P05.g.lo = N3.frac (-3101031093) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-24808248744 : Int) * 137438953472 = (-3101031093 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P05AtanValue.lo))) = q11EdgeS004G017082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082P05.g.hi = N3.frac (-6202062185) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-24808248740 : Int) * 274877906944 = (-6202062185 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P05AtanValue.hi))) = q11EdgeS004G017082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082P05.l.lo = N3.frac (791850320221) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791850320221 : Int) * 2199023255552 = (791850320221 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.lo) = q11EdgeS004G017082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082P05.l.hi = N3.frac (791850320223) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (791850320223 : Int) * 2199023255552 = (791850320223 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P05LogValue.hi) = q11EdgeS004G017082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082P05.a.lo = N3.frac (282099497247) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (282099497247 : Int) * 274877906944 = (282099497247 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G017082P05AtanValue.lo = q11EdgeS004G017082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082P05.a.hi = N3.frac (564198994495) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (564198994495 : Int) * 549755813888 = (564198994495 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G017082P05AtanValue.hi = q11EdgeS004G017082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082P05_exact : edge (q11EdgeS004G017082X - pinnedEdge 5) q11EdgeS004G017082Y = q11EdgeS004G017082P05 := by
  rw [q11EdgeS004G017082P05U_exact]
  exact q11EdgeS004G017082P05AtU_exact

end Li2Lean.P0.Q11Data
end
