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
def q11EdgeS001G003082E0U : Rat := ((751947712159329223561 : Rat) / 312848121442548445000)
def q11EdgeS001G003082E0LogArgument : Rat := ((565995856714420778130902936344551117520721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082E0AtanArgument : Rat := ((751947712159329223561 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082E0U_exact : q11EdgeS001G003082X = q11EdgeS001G003082E0U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082E0U = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751947712159329223561 : Int) * 312848121442548445000 = (751947712159329223561 : Int) * 312848121442548445000 := rfl
  have hBridge6 : q11EdgeS001G003082X = q11EdgeS001G003082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G003082E0LogArgument_exact : q11EdgeS001G003082E0U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082E0LogArgument := by
  have hBridge1 : q11EdgeS001G003082E0U = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751947712159329223561 : Int) * (751947712159329223561 : Int) * (97873947090131540135292816171918025000000 : Int) = (565425361821649434248246686344551117520721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082E0U * q11EdgeS001G003082E0U) = N3.frac (565425361821649434248246686344551117520721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0U ^ 2) = (q11EdgeS001G003082E0U * q11EdgeS001G003082E0U) := pow_two q11EdgeS001G003082E0U
  have hBridge8 : (q11EdgeS001G003082E0U ^ 2) = N3.frac (565425361821649434248246686344551117520721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((565425361821649434248246686344551117520721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (565995856714420778130902936344551117520721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082E0U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (565995856714420778130902936344551117520721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082E0LogArgument = N3.frac (565995856714420778130902936344551117520721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565995856714420778130902936344551117520721 : Int) * 97873947090131540135292816171918025000000 = (565995856714420778130902936344551117520721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082E0U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082E0AtanArgument_exact : q11EdgeS001G003082E0U / q11EdgeS001G003082Y = q11EdgeS001G003082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G003082E0U = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751947712159329223561 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (751947712159329223561 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082E0U / q11EdgeS001G003082Y) = N3.frac (751947712159329223561) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082E0AtanArgument = N3.frac (751947712159329223561) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751947712159329223561 : Int) * 23885034912500000000 = (751947712159329223561 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082E0U / q11EdgeS001G003082Y) = q11EdgeS001G003082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082E0LogK : Int := 3
def q11EdgeS001G003082E0LogDown : Rat := ((794796577935 : Rat) / 1099511627776)
def q11EdgeS001G003082E0LogUp : Rat := ((49674786121 : Rat) / 68719476736)
def q11EdgeS001G003082E0LogY : Rat := ((-304715049841 : Rat) / 1894308205711)
theorem q11EdgeS001G003082E0LogK_exact : logRed q11EdgeS001G003082E0LogArgument = q11EdgeS001G003082E0LogK := by
  have hBridge1 : q11EdgeS001G003082E0LogArgument = N3.frac (565995856714420778130902936344551117520721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (32206757944851110290067581143089323909681 : Int) * 565995856714420778130902936344551117520721 + (-186248660618572002654843646758680753449570 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082E0LogArgument.num = (565995856714420778130902936344551117520721 : Int) ∧ q11EdgeS001G003082E0LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (32206757944851110290067581143089323909681) (-186248660618572002654843646758680753449570) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 565995856714420778130902936344551117520721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (565995856714420778130902936344551117520721 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 565995856714420778130902936344551117520721 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391495788360526160541171264687672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565995856714420778130902936344551117520721 : Int) * 1 * (391495788360526160541171264687672100000000 : Int) = (565995856714420778130902936344551117520721 : Int) * 97873947090131540135292816171918025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082E0LogArgument / pow2z (2 : Int)) = N3.frac (565995856714420778130902936344551117520721) (391495788360526160541171264687672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391495788360526160541171264687672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391495788360526160541171264687672099999999 rfl
  have hInt41 : (4 : Int) * 391495788360526160541171264687672100000000 < (565995856714420778130902936344551117520721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132004416701157692228023750282964952562162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G003082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G003082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 565995856714420778130902936344551117520721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G003082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G003082E0LogDown_exact : rdn (q11EdgeS001G003082E0LogArgument / pow2z q11EdgeS001G003082E0LogK) = q11EdgeS001G003082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G003082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E0LogArgument = N3.frac (565995856714420778130902936344551117520721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782991576721052321082342529375344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565995856714420778130902936344551117520721 : Int) * 1 * (782991576721052321082342529375344200000000 : Int) = (565995856714420778130902936344551117520721 : Int) * 97873947090131540135292816171918025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E0LogArgument / pow2z q11EdgeS001G003082E0LogK) = N3.frac (565995856714420778130902936344551117520721) (782991576721052321082342529375344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782991576721052321082342529375344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794796577935 : Int) * 782991576721052321082342529375344200000000 ≤ (565995856714420778130902936344551117520721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722056067370932647819727090497593119146496 rfl
  have hInt18 : (565995856714420778130902936344551117520721 : Int) * 1099511627776 < ((794796577935 : Int)+1) * 782991576721052321082342529375344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60935509350119673262615438877751080853503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082E0LogArgument / pow2z q11EdgeS001G003082E0LogK)) = N3.frac (794796577935) 1099511627776 := root129_rdn_cert (794796577935 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082E0LogDown = N3.frac (794796577935) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794796577935 : Int) * 1099511627776 = (794796577935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082E0LogArgument / pow2z q11EdgeS001G003082E0LogK)) = q11EdgeS001G003082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082E0LogUp_exact : rup (q11EdgeS001G003082E0LogArgument / pow2z q11EdgeS001G003082E0LogK) = q11EdgeS001G003082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G003082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E0LogArgument = N3.frac (565995856714420778130902936344551117520721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782991576721052321082342529375344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565995856714420778130902936344551117520721 : Int) * 1 * (782991576721052321082342529375344200000000 : Int) = (565995856714420778130902936344551117520721 : Int) * 97873947090131540135292816171918025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E0LogArgument / pow2z q11EdgeS001G003082E0LogK) = N3.frac (565995856714420778130902936344551117520721) (782991576721052321082342529375344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782991576721052321082342529375344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794796577936 : Int)-1) * 782991576721052321082342529375344200000000 < (565995856714420778130902936344551117520721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 722056067370932647819727090497593119146495 rfl
  have hInt18 : (565995856714420778130902936344551117520721 : Int) * 1099511627776 ≤ (794796577936 : Int) * 782991576721052321082342529375344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60935509350119673262615438877751080853504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082E0LogArgument / pow2z q11EdgeS001G003082E0LogK)) = N3.frac (794796577936) 1099511627776 := root129_rup_cert (794796577936 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082E0LogUp = N3.frac (49674786121) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794796577936 : Int) * 68719476736 = (49674786121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082E0LogArgument / pow2z q11EdgeS001G003082E0LogK)) = q11EdgeS001G003082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082E0LogY_exact : logCoordinate q11EdgeS001G003082E0LogDown = q11EdgeS001G003082E0LogY := by
  have hBridge1 : q11EdgeS001G003082E0LogDown = N3.frac (794796577935) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794796577935 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304715049841 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082E0LogDown - (1 : Rat)) = N3.frac (-304715049841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794796577935 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894308205711 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082E0LogDown + (1 : Rat)) = N3.frac (1894308205711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304715049841 : Int) * 1099511627776 * (1894308205711 : Int) = (-304715049841 : Int) * 1099511627776 * (1894308205711 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082E0LogDown - (1 : Rat)) / (q11EdgeS001G003082E0LogDown + (1 : Rat))) = N3.frac (-304715049841) (1894308205711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082E0LogDown = ((q11EdgeS001G003082E0LogDown - (1 : Rat)) / (q11EdgeS001G003082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082E0LogDown = N3.frac (-304715049841) (1894308205711) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt23 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304715049841 : Int) * 1894308205711 = (-304715049841 : Int) * 1894308205711 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082E0LogDown = q11EdgeS001G003082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082E0LogH0 : Rat := ((2079687908652466048065939999178722220201706207587492471882223930756847479162363353915082736353790026050012117678483501331609068 : Rat) / 2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465)
def q11EdgeS001G003082E0LogH1 : Rat := ((194537369319933666638384617096467898281393566271364885352136442549069794866851083112714466014446436963 : Rat) / 574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665)
def q11EdgeS001G003082E0LogH2 : Rat := ((32625152218425362484901759120068623251437196718260725210411390176906148758368 : Rat) / 160105806330196762999346531936109450402636844568860559794472827958607470861865)
def q11EdgeS001G003082E0LogH3 : Rat := ((1300985989809300770653752484131129022183470937420079 : Rat) / 8923511686466229888773738113302228825743182002698613)
def q11EdgeS001G003082E0LogH4 : Rat := ((40308100714860739250298260 : Rat) / 355251954244178801008536579)
def q11EdgeS001G003082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082E0LogP1 : Rat := ((92851261599603114125281 : Rat) / 3588403578224028293015521)
def q11EdgeS001G003082E0LogP2 : Rat := ((8621356780637931851642400127416751465763328961 : Rat) / 12876640240211009940510444607939724135271546901441)
def q11EdgeS001G003082E0LogP3 : Rat := ((800503853782524730512672816496875917258415906585324293404280169563041 : Rat) / 46206581913476699278310687427448614834815828158401315958000816149670265761)
def q11EdgeS001G003082E0LogP4 : Rat := ((74327792739051644589077277995294449476011114172203196822266552759194239245130026832701339521 : Rat) / 165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481)
def q11EdgeS001G003082E0LogP5 : Rat := ((6901429327734765136613467792883757058534840918164454254245359751807932731394545078845742321574401081390524910530401 : Rat) / 594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601)
def q11EdgeS001G003082E0LogP6 : Rat := ((640806419920673733298707463732153483334490422563208242959825596378640004573574309805116011450373269407347586270548640011947182584873167681 : Rat) / 2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121)
theorem q11EdgeS001G003082E0LogH6_exact : hsum (q11EdgeS001G003082E0LogY ^ 2) 6 0 = q11EdgeS001G003082E0LogH6 := by
  have hBridge1 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt2 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge6 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge8 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082E0LogH5_exact : hsum (q11EdgeS001G003082E0LogY ^ 2) 5 1 = q11EdgeS001G003082E0LogH5 := by
  have hBridge1 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt2 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge6 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge8 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92851261599603114125281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3588403578224028293015521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH6)) = q11EdgeS001G003082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 5 0 q11EdgeS001G003082E0LogH6 q11EdgeS001G003082E0LogH5 q11EdgeS001G003082E0LogH6_exact hBridge32
theorem q11EdgeS001G003082E0LogH4_exact : hsum (q11EdgeS001G003082E0LogY ^ 2) 4 2 = q11EdgeS001G003082E0LogH4 := by
  have hBridge1 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt2 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge6 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge8 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E0LogH4 = N3.frac (40308100714860739250298260) (355251954244178801008536579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39472439360464311223170731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92851261599603114125281 : Int) * (1 : Int) * (39472439360464311223170731 : Int) = (92851261599603114125281 : Int) * 3588403578224028293015521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH5) = N3.frac (92851261599603114125281) (39472439360464311223170731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39472439360464311223170731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355251954244178801008536579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39472439360464311223170731 + (92851261599603114125281 : Int) * 9) * (355251954244178801008536579 : Int) = (40308100714860739250298260 : Int) * 9 * 39472439360464311223170731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH5)) = N3.frac (40308100714860739250298260) (355251954244178801008536579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355251954244178801008536579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355251954244178801008536579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40308100714860739250298260 : Int) * 355251954244178801008536579 = (40308100714860739250298260 : Int) * 355251954244178801008536579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH5)) = q11EdgeS001G003082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 4 1 q11EdgeS001G003082E0LogH5 q11EdgeS001G003082E0LogH4 q11EdgeS001G003082E0LogH5_exact hBridge32
theorem q11EdgeS001G003082E0LogH3_exact : hsum (q11EdgeS001G003082E0LogY ^ 2) 3 3 = q11EdgeS001G003082E0LogH3 := by
  have hBridge1 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt2 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge6 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge8 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E0LogH3 = N3.frac (1300985989809300770653752484131129022183470937420079) (8923511686466229888773738113302228825743182002698613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E0LogH4 = N3.frac (40308100714860739250298260) (355251954244178801008536579) := rfl
  have hInt19 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355251954244178801008536579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1274787383780889984110534016186032689391883143242659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92851261599603114125281 : Int) * (40308100714860739250298260 : Int) * (1274787383780889984110534016186032689391883143242659 : Int) = (3742658004058683791888352563585190398798256311060 : Int) * 3588403578224028293015521 * 355251954244178801008536579 := rfl
  have hBridge23 : ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH4) = N3.frac (3742658004058683791888352563585190398798256311060) (1274787383780889984110534016186032689391883143242659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1274787383780889984110534016186032689391883143242659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8923511686466229888773738113302228825743182002698613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1274787383780889984110534016186032689391883143242659 + (3742658004058683791888352563585190398798256311060 : Int) * 7) * (8923511686466229888773738113302228825743182002698613 : Int) = (1300985989809300770653752484131129022183470937420079 : Int) * 7 * 1274787383780889984110534016186032689391883143242659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH4)) = N3.frac (1300985989809300770653752484131129022183470937420079) (8923511686466229888773738113302228825743182002698613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8923511686466229888773738113302228825743182002698613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8923511686466229888773738113302228825743182002698613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1300985989809300770653752484131129022183470937420079 : Int) * 8923511686466229888773738113302228825743182002698613 = (1300985989809300770653752484131129022183470937420079 : Int) * 8923511686466229888773738113302228825743182002698613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH4)) = q11EdgeS001G003082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 3 2 q11EdgeS001G003082E0LogH4 q11EdgeS001G003082E0LogH3 q11EdgeS001G003082E0LogH4_exact hBridge32
theorem q11EdgeS001G003082E0LogH2_exact : hsum (q11EdgeS001G003082E0LogY ^ 2) 2 4 = q11EdgeS001G003082E0LogH2 := by
  have hBridge1 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt2 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge6 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge8 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E0LogH2 = N3.frac (32625152218425362484901759120068623251437196718260725210411390176906148758368) (160105806330196762999346531936109450402636844568860559794472827958607470861865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E0LogH3 = N3.frac (1300985989809300770653752484131129022183470937420079) (8923511686466229888773738113302228825743182002698613) := rfl
  have hInt19 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8923511686466229888773738113302228825743182002698613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32021161266039352599869306387221890080527368913772111958894565591721494172373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92851261599603114125281 : Int) * (1300985989809300770653752484131129022183470937420079 : Int) * (32021161266039352599869306387221890080527368913772111958894565591721494172373 : Int) = (120798190477201977006490546569346634181965560897722650303364917036930917199 : Int) * 3588403578224028293015521 * 8923511686466229888773738113302228825743182002698613 := rfl
  have hBridge23 : ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH3) = N3.frac (120798190477201977006490546569346634181965560897722650303364917036930917199) (32021161266039352599869306387221890080527368913772111958894565591721494172373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32021161266039352599869306387221890080527368913772111958894565591721494172373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160105806330196762999346531936109450402636844568860559794472827958607470861865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32021161266039352599869306387221890080527368913772111958894565591721494172373 + (120798190477201977006490546569346634181965560897722650303364917036930917199 : Int) * 5) * (160105806330196762999346531936109450402636844568860559794472827958607470861865 : Int) = (32625152218425362484901759120068623251437196718260725210411390176906148758368 : Int) * 5 * 32021161266039352599869306387221890080527368913772111958894565591721494172373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH3)) = N3.frac (32625152218425362484901759120068623251437196718260725210411390176906148758368) (160105806330196762999346531936109450402636844568860559794472827958607470861865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160105806330196762999346531936109450402636844568860559794472827958607470861865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160105806330196762999346531936109450402636844568860559794472827958607470861865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32625152218425362484901759120068623251437196718260725210411390176906148758368 : Int) * 160105806330196762999346531936109450402636844568860559794472827958607470861865 = (32625152218425362484901759120068623251437196718260725210411390176906148758368 : Int) * 160105806330196762999346531936109450402636844568860559794472827958607470861865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH3)) = q11EdgeS001G003082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 2 3 q11EdgeS001G003082E0LogH3 q11EdgeS001G003082E0LogH2 q11EdgeS001G003082E0LogH3_exact hBridge32
theorem q11EdgeS001G003082E0LogH1_exact : hsum (q11EdgeS001G003082E0LogY ^ 2) 1 5 = q11EdgeS001G003082E0LogH1 := by
  have hBridge1 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt2 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge6 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge8 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E0LogH1 = N3.frac (194537369319933666638384617096467898281393566271364885352136442549069794866851083112714466014446436963) (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E0LogH2 = N3.frac (32625152218425362484901759120068623251437196718260725210411390176906148758368) (160105806330196762999346531936109450402636844568860559794472827958607470861865) := rfl
  have hInt19 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160105806330196762999346531936109450402636844568860559794472827958607470861865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92851261599603114125281 : Int) * (32625152218425362484901759120068623251437196718260725210411390176906148758368 : Int) * (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 : Int) = (3029286543359885210084389013019042665371887457171435379824202848810145677095540156065665580549101408 : Int) * 3588403578224028293015521 * 160105806330196762999346531936109450402636844568860559794472827958607470861865 := rfl
  have hBridge23 : ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH2) = N3.frac (3029286543359885210084389013019042665371887457171435379824202848810145677095540156065665580549101408) (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 + (3029286543359885210084389013019042665371887457171435379824202848810145677095540156065665580549101408 : Int) * 3) * (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 : Int) = (194537369319933666638384617096467898281393566271364885352136442549069794866851083112714466014446436963 : Int) * 3 * 574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH2)) = N3.frac (194537369319933666638384617096467898281393566271364885352136442549069794866851083112714466014446436963) (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194537369319933666638384617096467898281393566271364885352136442549069794866851083112714466014446436963 : Int) * 574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 = (194537369319933666638384617096467898281393566271364885352136442549069794866851083112714466014446436963 : Int) * 574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH2)) = q11EdgeS001G003082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 1 4 q11EdgeS001G003082E0LogH2 q11EdgeS001G003082E0LogH1 q11EdgeS001G003082E0LogH2_exact hBridge32
theorem q11EdgeS001G003082E0LogH0_exact : hsum (q11EdgeS001G003082E0LogY ^ 2) 0 6 = q11EdgeS001G003082E0LogH0 := by
  have hBridge1 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt2 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge6 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge8 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E0LogH0 = N3.frac (2079687908652466048065939999178722220201706207587492471882223930756847479162363353915082736353790026050012117678483501331609068) (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E0LogH1 = N3.frac (194537369319933666638384617096467898281393566271364885352136442549069794866851083112714466014446436963) (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665) := rfl
  have hInt19 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92851261599603114125281 : Int) * (194537369319933666638384617096467898281393566271364885352136442549069794866851083112714466014446436963 : Int) * (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 : Int) = (18063040169623765841699767655993141032310378890604723156533319398172046537503802630726481081753373247524793948975366851161603 : Int) * 3588403578224028293015521 * 574524248329721344284900684250346566848065036442580349916936719100778947569266628869946401301692006665 := rfl
  have hBridge23 : ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH1) = N3.frac (18063040169623765841699767655993141032310378890604723156533319398172046537503802630726481081753373247524793948975366851161603) (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 + (18063040169623765841699767655993141032310378890604723156533319398172046537503802630726481081753373247524793948975366851161603 : Int) * 1) * (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 : Int) = (2079687908652466048065939999178722220201706207587492471882223930756847479162363353915082736353790026050012117678483501331609068 : Int) * 1 * 2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH1)) = N3.frac (2079687908652466048065939999178722220201706207587492471882223930756847479162363353915082736353790026050012117678483501331609068) (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2079687908652466048065939999178722220201706207587492471882223930756847479162363353915082736353790026050012117678483501331609068 : Int) * 2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 = (2079687908652466048065939999178722220201706207587492471882223930756847479162363353915082736353790026050012117678483501331609068 : Int) * 2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082E0LogY ^ 2) * q11EdgeS001G003082E0LogH1)) = q11EdgeS001G003082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 0 5 q11EdgeS001G003082E0LogH1 q11EdgeS001G003082E0LogH0 q11EdgeS001G003082E0LogH1_exact hBridge32
theorem q11EdgeS001G003082E0LogP0_exact : (q11EdgeS001G003082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082E0LogP0 := by
  have hBridge1 : q11EdgeS001G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082E0LogP1_exact : (q11EdgeS001G003082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082E0LogP1 := by
  have hBridge1 : q11EdgeS001G003082E0LogP1 = N3.frac (92851261599603114125281) (3588403578224028293015521) := rfl
  have hBridge2 : q11EdgeS001G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt4 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge8 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge10 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92851261599603114125281 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1 * 3588403578224028293015521 := rfl
  have hBridge15 : (q11EdgeS001G003082E0LogP0 * (q11EdgeS001G003082E0LogY ^ 2)) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92851261599603114125281 : Int) * 3588403578224028293015521 = (92851261599603114125281 : Int) * 3588403578224028293015521 := rfl
  have hBridge19 : (q11EdgeS001G003082E0LogP0 * (q11EdgeS001G003082E0LogY ^ 2)) = q11EdgeS001G003082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 0 q11EdgeS001G003082E0LogP0 q11EdgeS001G003082E0LogP1 q11EdgeS001G003082E0LogP0_exact hBridge19
theorem q11EdgeS001G003082E0LogP2_exact : (q11EdgeS001G003082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082E0LogP2 := by
  have hBridge1 : q11EdgeS001G003082E0LogP2 = N3.frac (8621356780637931851642400127416751465763328961) (12876640240211009940510444607939724135271546901441) := rfl
  have hBridge2 : q11EdgeS001G003082E0LogP1 = N3.frac (92851261599603114125281) (3588403578224028293015521) := rfl
  have hBridge3 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt4 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge8 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge10 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge9.trans hBridge8
  have hInt11 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12876640240211009940510444607939724135271546901441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92851261599603114125281 : Int) * (92851261599603114125281 : Int) * (12876640240211009940510444607939724135271546901441 : Int) = (8621356780637931851642400127416751465763328961 : Int) * 3588403578224028293015521 * 3588403578224028293015521 := rfl
  have hBridge15 : (q11EdgeS001G003082E0LogP1 * (q11EdgeS001G003082E0LogY ^ 2)) = N3.frac (8621356780637931851642400127416751465763328961) (12876640240211009940510444607939724135271546901441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12876640240211009940510444607939724135271546901441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12876640240211009940510444607939724135271546901441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8621356780637931851642400127416751465763328961 : Int) * 12876640240211009940510444607939724135271546901441 = (8621356780637931851642400127416751465763328961 : Int) * 12876640240211009940510444607939724135271546901441 := rfl
  have hBridge19 : (q11EdgeS001G003082E0LogP1 * (q11EdgeS001G003082E0LogY ^ 2)) = q11EdgeS001G003082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 1 q11EdgeS001G003082E0LogP1 q11EdgeS001G003082E0LogP2 q11EdgeS001G003082E0LogP1_exact hBridge19
theorem q11EdgeS001G003082E0LogP3_exact : (q11EdgeS001G003082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082E0LogP3 := by
  have hBridge1 : q11EdgeS001G003082E0LogP3 = N3.frac (800503853782524730512672816496875917258415906585324293404280169563041) (46206581913476699278310687427448614834815828158401315958000816149670265761) := rfl
  have hBridge2 : q11EdgeS001G003082E0LogP2 = N3.frac (8621356780637931851642400127416751465763328961) (12876640240211009940510444607939724135271546901441) := rfl
  have hBridge3 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt4 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge8 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge10 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge9.trans hBridge8
  have hInt11 : (12876640240211009940510444607939724135271546901441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46206581913476699278310687427448614834815828158401315958000816149670265761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8621356780637931851642400127416751465763328961 : Int) * (92851261599603114125281 : Int) * (46206581913476699278310687427448614834815828158401315958000816149670265761 : Int) = (800503853782524730512672816496875917258415906585324293404280169563041 : Int) * 12876640240211009940510444607939724135271546901441 * 3588403578224028293015521 := rfl
  have hBridge15 : (q11EdgeS001G003082E0LogP2 * (q11EdgeS001G003082E0LogY ^ 2)) = N3.frac (800503853782524730512672816496875917258415906585324293404280169563041) (46206581913476699278310687427448614834815828158401315958000816149670265761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46206581913476699278310687427448614834815828158401315958000816149670265761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46206581913476699278310687427448614834815828158401315958000816149670265761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (800503853782524730512672816496875917258415906585324293404280169563041 : Int) * 46206581913476699278310687427448614834815828158401315958000816149670265761 = (800503853782524730512672816496875917258415906585324293404280169563041 : Int) * 46206581913476699278310687427448614834815828158401315958000816149670265761 := rfl
  have hBridge19 : (q11EdgeS001G003082E0LogP2 * (q11EdgeS001G003082E0LogY ^ 2)) = q11EdgeS001G003082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 2 q11EdgeS001G003082E0LogP2 q11EdgeS001G003082E0LogP3 q11EdgeS001G003082E0LogP2_exact hBridge19
theorem q11EdgeS001G003082E0LogP4_exact : (q11EdgeS001G003082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082E0LogP4 := by
  have hBridge1 : q11EdgeS001G003082E0LogP4 = N3.frac (74327792739051644589077277995294449476011114172203196822266552759194239245130026832701339521) (165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481) := rfl
  have hBridge2 : q11EdgeS001G003082E0LogP3 = N3.frac (800503853782524730512672816496875917258415906585324293404280169563041) (46206581913476699278310687427448614834815828158401315958000816149670265761) := rfl
  have hBridge3 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt4 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge8 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge10 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge9.trans hBridge8
  have hInt11 : (46206581913476699278310687427448614834815828158401315958000816149670265761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800503853782524730512672816496875917258415906585324293404280169563041 : Int) * (92851261599603114125281 : Int) * (165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481 : Int) = (74327792739051644589077277995294449476011114172203196822266552759194239245130026832701339521 : Int) * 46206581913476699278310687427448614834815828158401315958000816149670265761 * 3588403578224028293015521 := rfl
  have hBridge15 : (q11EdgeS001G003082E0LogP3 * (q11EdgeS001G003082E0LogY ^ 2)) = N3.frac (74327792739051644589077277995294449476011114172203196822266552759194239245130026832701339521) (165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74327792739051644589077277995294449476011114172203196822266552759194239245130026832701339521 : Int) * 165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481 = (74327792739051644589077277995294449476011114172203196822266552759194239245130026832701339521 : Int) * 165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481 := rfl
  have hBridge19 : (q11EdgeS001G003082E0LogP3 * (q11EdgeS001G003082E0LogY ^ 2)) = q11EdgeS001G003082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 3 q11EdgeS001G003082E0LogP3 q11EdgeS001G003082E0LogP4 q11EdgeS001G003082E0LogP3_exact hBridge19
theorem q11EdgeS001G003082E0LogP5_exact : (q11EdgeS001G003082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082E0LogP5 := by
  have hBridge1 : q11EdgeS001G003082E0LogP5 = N3.frac (6901429327734765136613467792883757058534840918164454254245359751807932731394545078845742321574401081390524910530401) (594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601) := rfl
  have hBridge2 : q11EdgeS001G003082E0LogP4 = N3.frac (74327792739051644589077277995294449476011114172203196822266552759194239245130026832701339521) (165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481) := rfl
  have hBridge3 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt4 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge8 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge10 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge9.trans hBridge8
  have hInt11 : (165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74327792739051644589077277995294449476011114172203196822266552759194239245130026832701339521 : Int) * (92851261599603114125281 : Int) * (594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601 : Int) = (6901429327734765136613467792883757058534840918164454254245359751807932731394545078845742321574401081390524910530401 : Int) * 165807863875821455782078119552769571961923531440860129846157783290268094536584885676752208167876481 * 3588403578224028293015521 := rfl
  have hBridge15 : (q11EdgeS001G003082E0LogP4 * (q11EdgeS001G003082E0LogY ^ 2)) = N3.frac (6901429327734765136613467792883757058534840918164454254245359751807932731394545078845742321574401081390524910530401) (594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6901429327734765136613467792883757058534840918164454254245359751807932731394545078845742321574401081390524910530401 : Int) * 594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601 = (6901429327734765136613467792883757058534840918164454254245359751807932731394545078845742321574401081390524910530401 : Int) * 594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601 := rfl
  have hBridge19 : (q11EdgeS001G003082E0LogP4 * (q11EdgeS001G003082E0LogY ^ 2)) = q11EdgeS001G003082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 4 q11EdgeS001G003082E0LogP4 q11EdgeS001G003082E0LogP5 q11EdgeS001G003082E0LogP4_exact hBridge19
theorem q11EdgeS001G003082E0LogP6_exact : (q11EdgeS001G003082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082E0LogP6 := by
  have hBridge1 : q11EdgeS001G003082E0LogP6 = N3.frac (640806419920673733298707463732153483334490422563208242959825596378640004573574309805116011450373269407347586270548640011947182584873167681) (2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121) := rfl
  have hBridge2 : q11EdgeS001G003082E0LogP5 = N3.frac (6901429327734765136613467792883757058534840918164454254245359751807932731394545078845742321574401081390524910530401) (594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601) := rfl
  have hBridge3 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hInt4 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge8 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge10 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge9.trans hBridge8
  have hInt11 : (594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6901429327734765136613467792883757058534840918164454254245359751807932731394545078845742321574401081390524910530401 : Int) * (92851261599603114125281 : Int) * (2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121 : Int) = (640806419920673733298707463732153483334490422563208242959825596378640004573574309805116011450373269407347586270548640011947182584873167681 : Int) * 594985532029680312330228061045520657768945405107326911609145919584033313888848355349020564292074070072867914496250543861601 * 3588403578224028293015521 := rfl
  have hBridge15 : (q11EdgeS001G003082E0LogP5 * (q11EdgeS001G003082E0LogY ^ 2)) = N3.frac (640806419920673733298707463732153483334490422563208242959825596378640004573574309805116011450373269407347586270548640011947182584873167681) (2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (640806419920673733298707463732153483334490422563208242959825596378640004573574309805116011450373269407347586270548640011947182584873167681 : Int) * 2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121 = (640806419920673733298707463732153483334490422563208242959825596378640004573574309805116011450373269407347586270548640011947182584873167681 : Int) * 2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121 := rfl
  have hBridge19 : (q11EdgeS001G003082E0LogP5 * (q11EdgeS001G003082E0LogY ^ 2)) = q11EdgeS001G003082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0LogY ^ 2) 5 q11EdgeS001G003082E0LogP5 q11EdgeS001G003082E0LogP6 q11EdgeS001G003082E0LogP5_exact hBridge19
def q11EdgeS001G003082E0LogPositive : QI := ⟨((1929539949839 : Rat) / 1099511627776), ((1929539950059 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082E0LogPositive_exact : logPos q11EdgeS001G003082E0LogArgument q11EdgeS001G003082E0LogK = q11EdgeS001G003082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082E0LogArgument q11EdgeS001G003082E0LogK q11EdgeS001G003082E0LogDown q11EdgeS001G003082E0LogUp q11EdgeS001G003082E0LogY q11EdgeS001G003082E0LogH0 q11EdgeS001G003082E0LogP6 q11EdgeS001G003082E0LogPositive
    q11EdgeS001G003082E0LogDown_exact q11EdgeS001G003082E0LogUp_exact q11EdgeS001G003082E0LogY_exact q11EdgeS001G003082E0LogH0_exact q11EdgeS001G003082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E0LogDown = N3.frac (794796577935) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082E0LogUp = N3.frac (49674786121) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G003082E0LogY = N3.frac (-304715049841) (1894308205711) := rfl
  have hBridge7 : q11EdgeS001G003082E0LogH0 = N3.frac (2079687908652466048065939999178722220201706207587492471882223930756847479162363353915082736353790026050012117678483501331609068) (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465) := rfl
  have hBridge8 : q11EdgeS001G003082E0LogP6 = N3.frac (640806419920673733298707463732153483334490422563208242959825596378640004573574309805116011450373269407347586270548640011947182584873167681) (2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794796577935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794796577934 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894308205711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894308205710 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304715049841 : Int) * 1 < (0 : Int) * 1894308205711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304715049840 rfl
  have hBridge16 : q11EdgeS001G003082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082E0LogY) = N3.frac (304715049841) (1894308205711) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304715049841) (1894308205711))
  have hInt18 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304715049841 : Int) * (2079687908652466048065939999178722220201706207587492471882223930756847479162363353915082736353790026050012117678483501331609068 : Int) * (3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 : Int) = (-633712204738761246983973208504259840395457084118261860937804156142495712464994758319586358489683790397078130797053057321557447024347558188 : Int) * 1894308205711 * 2061624868482842282224240231522729079169395828696887748725690611358675432624859551284356255272036652802487323729508134480447465 := rfl
  have hBridge22 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0) = N3.frac (-633712204738761246983973208504259840395457084118261860937804156142495712464994758319586358489683790397078130797053057321557447024347558188) (3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-633712204738761246983973208504259840395457084118261860937804156142495712464994758319586358489683790397078130797053057321557447024347558188 : Int) * (3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 : Int) = (-1267424409477522493967946417008519680790914168236523721875608312284991424929989516639172716979367580794156261594106114643114894048695116376 : Int) * 1 * 3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) = N3.frac (-1267424409477522493967946417008519680790914168236523721875608312284991424929989516639172716979367580794156261594106114643114894048695116376) (3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4044439347820457690254789071673505088848651045756301724864538706438591735472002292213664135907963384096690278851184421587581842481370948032951287947319932190031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304715049841 : Int) * (640806419920673733298707463732153483334490422563208242959825596378640004573574309805116011450373269407347586270548640011947182584873167681 : Int) * (4044439347820457690254789071673505088848651045756301724864538706438591735472002292213664135907963384096690278851184421587581842481370948032951287947319932190031 : Int) = (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721 : Int) * 1894308205711 * 2135048212126832028071488767961429262155402446965492917279568686792875079777352339817356501550824941654124200626107785318080912350910404968368909121 := rfl
  have hBridge32 : ((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) = N3.frac (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721) (4044439347820457690254789071673505088848651045756301724864538706438591735472002292213664135907963384096690278851184421587581842481370948032951287947319932190031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894308205711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304715049841 : Int) * (-304715049841 : Int) * (3588403578224028293015521 : Int) = (92851261599603114125281 : Int) * 1894308205711 * 1894308205711 := rfl
  have hBridge37 : (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) = N3.frac (92851261599603114125281) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082E0LogY ^ 2) = (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogY) := pow_two q11EdgeS001G003082E0LogY
  have hBridge39 : (q11EdgeS001G003082E0LogY ^ 2) = N3.frac (92851261599603114125281) (3588403578224028293015521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3588403578224028293015521 - (92851261599603114125281 : Int) * 1) * (3588403578224028293015521 : Int) = (3495552316624425178890240 : Int) * 1 * 3588403578224028293015521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2)) = N3.frac (3495552316624425178890240) (3588403578224028293015521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4044439347820457690254789071673505088848651045756301724864538706438591735472002292213664135907963384096690278851184421587581842481370948032951287947319932190031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3588403578224028293015521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3939787993054485861873313427733406309248771170514039060392498231182734713824625414014662631316311092900046920072401245462062409205426079525063285028470537584640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3495552316624425178890240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721 : Int) * 3588403578224028293015521 * (3939787993054485861873313427733406309248771170514039060392498231182734713824625414014662631316311092900046920072401245462062409205426079525063285028470537584640 : Int) = (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721 : Int) * 4044439347820457690254789071673505088848651045756301724864538706438591735472002292213664135907963384096690278851184421587581842481370948032951287947319932190031 * (3495552316624425178890240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))) = N3.frac (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721) (3939787993054485861873313427733406309248771170514039060392498231182734713824625414014662631316311092900046920072401245462062409205426079525063285028470537584640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3939787993054485861873313427733406309248771170514039060392498231182734713824625414014662631316311092900046920072401245462062409205426079525063285028470537584640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1969893996527242930936656713866703154624385585257019530196249115591367356912312707007331315658155546450023460036200622731031204602713039762531642514235268792320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721 : Int) * (1969893996527242930936656713866703154624385585257019530196249115591367356912312707007331315658155546450023460036200622731031204602713039762531642514235268792320 : Int) = (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721 : Int) * 1 * 3939787993054485861873313427733406309248771170514039060392498231182734713824625414014662631316311092900046920072401245462062409205426079525063285028470537584640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2)))) = N3.frac (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721) (1969893996527242930936656713866703154624385585257019530196249115591367356912312707007331315658155546450023460036200622731031204602713039762531642514235268792320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G003082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G003082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G003082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G003082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((49674786121 : Int) * 1099511627776 - (794796577935 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G003082E0LogUp - q11EdgeS001G003082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794796577935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794796577935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794796577935 : Int) = (1 : Int) * 1099511627776 * (794796577935 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082E0LogUp - q11EdgeS001G003082E0LogDown) / q11EdgeS001G003082E0LogDown) = N3.frac (1) (794796577935) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1969893996527242930936656713866703154624385585257019530196249115591367356912312707007331315658155546450023460036200622731031204602713039762531642514235268792320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1267424409477522493967946417008519680790914168236523721875608312284991424929989516639172716979367580794156261594106114643114894048695116376 : Int) * 1969893996527242930936656713866703154624385585257019530196249115591367356912312707007331315658155546450023460036200622731031204602713039762531642514235268792320 - (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721 : Int) * 3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615) * (455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920 : Int) = (-147678277734955763447620558221718616490626796348324945525437909823821553567485094065189521987982700335905785739477479342565058992847806095799931983586685015813559 : Int) * 3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 * 1969893996527242930936656713866703154624385585257019530196249115591367356912312707007331315658155546450023460036200622731031204602713039762531642514235268792320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))))) = N3.frac (-147678277734955763447620558221718616490626796348324945525437909823821553567485094065189521987982700335905785739477479342565058992847806095799931983586685015813559) (455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-147678277734955763447620558221718616490626796348324945525437909823821553567485094065189521987982700335905785739477479342565058992847806095799931983586685015813559 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920) * (43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 : Int) = (76156832290988472225546457032103756687050043790398336909054284995870870638558625848493498878942232247665314800606484040900345563355857105230044198358105371420706077248983565817 : Int) * 455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))))) + ((q11EdgeS001G003082E0LogK : Rat) * L2.lo)) = N3.frac (76156832290988472225546457032103756687050043790398336909054284995870870638558625848493498878942232247665314800606484040900345563355857105230044198358105371420706077248983565817) (43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1969893996527242930936656713866703154624385585257019530196249115591367356912312707007331315658155546450023460036200622731031204602713039762531642514235268792320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1267424409477522493967946417008519680790914168236523721875608312284991424929989516639172716979367580794156261594106114643114894048695116376 : Int) * 1969893996527242930936656713866703154624385585257019530196249115591367356912312707007331315658155546450023460036200622731031204602713039762531642514235268792320 + (195263360184560871908415186152021848548531011985685150726365293961184838101433163763783100425887617485514040282041276151655252576809154502579465388721 : Int) * 3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615) * (455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920 : Int) = (-147678277644744091042353435400030800488392702318903617988051370188240787757417698862327400329114907939145706461169992732261989410783079405314102603394972006224457 : Int) * 3905352905464909318429604783126040143275341478482729354578541208732171094629214367566849483468070835962906041891866946932235328636548472615 * 1969893996527242930936656713866703154624385585257019530196249115591367356912312707007331315658155546450023460036200622731031204602713039762531642514235268792320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))))) = N3.frac (-147678277644744091042353435400030800488392702318903617988051370188240787757417698862327400329114907939145706461169992732261989410783079405314102603394972006224457) (455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794796577935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (91009102639558623409273540180641685743646614038874302295066709140321171889348847063738706783406786245991083853672468770173641652645342437028961884157669418205184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-147678277644744091042353435400030800488392702318903617988051370188240787757417698862327400329114907939145706461169992732261989410783079405314102603394972006224457 : Int) * 794796577935 + (1 : Int) * 455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920) * (91009102639558623409273540180641685743646614038874302295066709140321171889348847063738706783406786245991083853672468770173641652645342437028961884157669418205184 : Int) = (-29535655528834312050333954986919366351780853320961902505099106138145333292207470331786165313277715639667435602458743935719707965532693921709341434870694528995445 : Int) * 455045513197793117046367700903208428718233070194371511475333545701605859446744235318693533917033931229955419268362343850868208263226712185144809420788347091025920 * 794796577935 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))))) + ((q11EdgeS001G003082E0LogUp - q11EdgeS001G003082E0LogDown) / q11EdgeS001G003082E0LogDown)) = N3.frac (-29535655528834312050333954986919366351780853320961902505099106138145333292207470331786165313277715639667435602458743935719707965532693921709341434870694528995445) (91009102639558623409273540180641685743646614038874302295066709140321171889348847063738706783406786245991083853672468770173641652645342437028961884157669418205184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91009102639558623409273540180641685743646614038874302295066709140321171889348847063738706783406786245991083853672468770173641652645342437028961884157669418205184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-29535655528834312050333954986919366351780853320961902505099106138145333292207470331786165313277715639667435602458743935719707965532693921709341434870694528995445 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 91009102639558623409273540180641685743646614038874302295066709140321171889348847063738706783406786245991083853672468770173641652645342437028961884157669418205184) * (43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 : Int) = (76156832299646328518015092574660058193365430833991272307737554338644117560181259119077940350035825353317617383245688205181845943203328677992135781040037106210723055347124763143 : Int) * 91009102639558623409273540180641685743646614038874302295066709140321171889348847063738706783406786245991083853672468770173641652645342437028961884157669418205184 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))))) + ((q11EdgeS001G003082E0LogUp - q11EdgeS001G003082E0LogDown) / q11EdgeS001G003082E0LogDown)) + ((q11EdgeS001G003082E0LogK : Rat) * L2.hi)) = N3.frac (76156832299646328518015092574660058193365430833991272307737554338644117560181259119077940350035825353317617383245688205181845943203328677992135781040037106210723055347124763143) (43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929539949839 : Int) * 43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 ≤ (76156832290988472225546457032103756687050043790398336909054284995870870638558625848493498878942232247665314800606484040900345563355857105230044198358105371420706077248983565817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4352633810020390000002085510014477836753425533119008909034181710172679944475741650940510873950404935701309256401501039475946090227655678320972960864975619285520492922501332992 rfl
  have hInt115 : (76156832290988472225546457032103756687050043790398336909054284995870870638558625848493498878942232247665314800606484040900345563355857105230044198358105371420706077248983565817 : Int) * 1099511627776 < ((1929539949839 : Int)+1) * 43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39043888063243266334528525614330198058768984878178933393224647950396116160598591093533283483066533391130071517940305739514628580871693551982296370188600572714479507077498667007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))))) + ((q11EdgeS001G003082E0LogK : Rat) * L2.lo))) = N3.frac (1929539949839) 1099511627776 := root129_rdn_cert (1929539949839 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929539950059 : Int)-1) * 43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 < (76156832299646328518015092574660058193365430833991272307737554338644117560181259119077940350035825353317617383245688205181845943203328677992135781040037106210723055347124763143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19928008748153447559566238613602409053674217199122646844400910903688931476990771353096153127615270279749048457896016570195868685004314702903842843214886714649289044718379859967 rfl
  have hInt119 : (76156832299646328518015092574660058193365430833991272307737554338644117560181259119077940350035825353317617383245688205181845943203328677992135781040037106210723055347124763143 : Int) * 1099511627776 ≤ (1929539950059 : Int) * 43396521873263656334530611124344675895522410411297942302258829660568796105074332744473794357016938326831380774341806778990574671099349230303269331053576192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23468513125110208774964372510742266841848193212175295457857918756879864628083561391377641229401668047082332316445790208794705986095034527399426487838689477350710955281620140032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))))) + ((q11EdgeS001G003082E0LogUp - q11EdgeS001G003082E0LogDown) / q11EdgeS001G003082E0LogDown)) + ((q11EdgeS001G003082E0LogK : Rat) * L2.hi))) = N3.frac (1929539950059) 1099511627776 := root129_rup_cert (1929539950059 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082E0LogPositive.lo = N3.frac (1929539949839) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G003082E0LogPositive.hi = N3.frac (1929539950059) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929539949839 : Int) * 1099511627776 = (1929539949839 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))))) + ((q11EdgeS001G003082E0LogK : Rat) * L2.lo))) = q11EdgeS001G003082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929539950059 : Int) * 1099511627776 = (1929539950059 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082E0LogY * q11EdgeS001G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E0LogY) * q11EdgeS001G003082E0LogP6) / ((1 : Rat) - (q11EdgeS001G003082E0LogY ^ 2))))) + ((q11EdgeS001G003082E0LogUp - q11EdgeS001G003082E0LogDown) / q11EdgeS001G003082E0LogDown)) + ((q11EdgeS001G003082E0LogK : Rat) * L2.hi))) = q11EdgeS001G003082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082E0LogValue : QI := ⟨((1929539949839 : Rat) / 1099511627776), ((1929539950059 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082E0LogValue_exact : logI q11EdgeS001G003082E0LogArgument = q11EdgeS001G003082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082E0LogArgument q11EdgeS001G003082E0LogK q11EdgeS001G003082E0LogPositive q11EdgeS001G003082E0LogValue q11EdgeS001G003082E0LogK_exact q11EdgeS001G003082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E0LogArgument = N3.frac (565995856714420778130902936344551117520721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (565995856714420778130902936344551117520721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565995856714420778130902936344551117520720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082E0LogPositive.lo = N3.frac (1929539949839) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G003082E0LogPositive.hi = N3.frac (1929539950059) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G003082E0LogValue.lo = N3.frac (1929539949839) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G003082E0LogValue.hi = N3.frac (1929539950059) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929539949839 : Int) * 1099511627776 = (1929539949839 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G003082E0LogPositive.lo = q11EdgeS001G003082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1929539950059 : Int) * 1099511627776 = (1929539950059 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G003082E0LogPositive.hi = q11EdgeS001G003082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082E0AtanMagnitude : Rat := ((751947712159329223561 : Rat) / 23885034912500000000)
def q11EdgeS001G003082E0AtanReduced : Rat := ((23885034912500000000 : Rat) / 751947712159329223561)
def q11EdgeS001G003082E0AtanRatio : Rat := ((23885034912500000000 : Rat) / 751947712159329223561)
def q11EdgeS001G003082E0AtanDown : Rat := ((4365641585 : Rat) / 137438953472)
def q11EdgeS001G003082E0AtanUp : Rat := ((34925132681 : Rat) / 1099511627776)
def q11EdgeS001G003082E0AtanIndex : Nat := 0
theorem q11EdgeS001G003082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082E0AtanArgument = q11EdgeS001G003082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082E0AtanArgument = N3.frac (751947712159329223561) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (751947712159329223561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751947712159329223561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082E0AtanMagnitude = N3.frac (751947712159329223561) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751947712159329223561 : Int) * 23885034912500000000 = (751947712159329223561 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082E0AtanArgument = q11EdgeS001G003082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082E0AtanMagnitude = q11EdgeS001G003082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G003082E0AtanMagnitude = N3.frac (751947712159329223561) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (751947712159329223561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728062677246829223560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (751947712159329223561 : Int) = (23885034912500000000 : Int) * 1 * (751947712159329223561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082E0AtanMagnitude) = N3.frac (23885034912500000000) (751947712159329223561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082E0AtanReduced = N3.frac (23885034912500000000) (751947712159329223561) := rfl
  have hInt14 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 751947712159329223561 = (23885034912500000000 : Int) * 751947712159329223561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082E0AtanMagnitude) = q11EdgeS001G003082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082E0AtanIndex_exact : atIdx q11EdgeS001G003082E0AtanReduced = q11EdgeS001G003082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G003082E0AtanReduced = N3.frac (23885034912500000000) (751947712159329223561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751947712159329223561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751947712159329223560 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 751947712159329223561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560867432859329223560 rfl
  have hBridge13 : q11EdgeS001G003082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082E0AtanIndex]
theorem q11EdgeS001G003082E0AtanRatio_exact : (q11EdgeS001G003082E0AtanReduced - (q11EdgeS001G003082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082E0AtanReduced * ((q11EdgeS001G003082E0AtanIndex : Rat) / 4)) = q11EdgeS001G003082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G003082E0AtanReduced = N3.frac (23885034912500000000) (751947712159329223561) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 751947712159329223561) * (751947712159329223561 : Int) = (23885034912500000000 : Int) * 751947712159329223561 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082E0AtanReduced - ((q11EdgeS001G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (751947712159329223561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751947712159329223561 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082E0AtanReduced * ((q11EdgeS001G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082E0AtanReduced * ((q11EdgeS001G003082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (751947712159329223561 : Int) = (23885034912500000000 : Int) * 751947712159329223561 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082E0AtanReduced - ((q11EdgeS001G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082E0AtanReduced * ((q11EdgeS001G003082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (751947712159329223561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082E0AtanRatio = N3.frac (23885034912500000000) (751947712159329223561) := rfl
  have hInt35 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751947712159329223561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 751947712159329223561 = (23885034912500000000 : Int) * 751947712159329223561 := rfl
  have hBridge38 : ((q11EdgeS001G003082E0AtanReduced - ((q11EdgeS001G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082E0AtanReduced * ((q11EdgeS001G003082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082E0AtanDown_exact : rdn q11EdgeS001G003082E0AtanRatio = q11EdgeS001G003082E0AtanDown := by
  have hBridge1 : q11EdgeS001G003082E0AtanRatio = N3.frac (23885034912500000000) (751947712159329223561) := rfl
  have hInt2 : 0 < (751947712159329223561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34925132680 : Int) * 751947712159329223561 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542442296930692926520 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((34925132680 : Int)+1) * 751947712159329223561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209505415228636297040 rfl
  have hBridge5 : (rdn q11EdgeS001G003082E0AtanRatio) = N3.frac (34925132680) 1099511627776 := root129_rdn_cert (34925132680 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34925132680 : Int) * 137438953472 = (4365641585 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082E0AtanRatio) = q11EdgeS001G003082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082E0AtanUp_exact : rup q11EdgeS001G003082E0AtanRatio = q11EdgeS001G003082E0AtanUp := by
  have hBridge1 : q11EdgeS001G003082E0AtanRatio = N3.frac (23885034912500000000) (751947712159329223561) := rfl
  have hInt2 : 0 < (751947712159329223561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34925132681 : Int)-1) * 751947712159329223561 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542442296930692926519 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (34925132681 : Int) * 751947712159329223561 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209505415228636297041 rfl
  have hBridge5 : (rup q11EdgeS001G003082E0AtanRatio) = N3.frac (34925132681) 1099511627776 := root129_rup_cert (34925132681 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082E0AtanUp = N3.frac (34925132681) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34925132681 : Int) * 1099511627776 = (34925132681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082E0AtanRatio) = q11EdgeS001G003082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082E0AtanH0 : Rat := ((1666040794678733145952097145952269226926733609426474545825517147868428188632769267895073690494370020017557265837857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS001G003082E0AtanH1 : Rat := ((29391915695125813031459864375495601277269261214397071357238048301287656114855833940133365951 : Rat) / (693 * 2 ^ 296))
def q11EdgeS001G003082E0AtanH2 : Rat := ((4667447193360853588046827162545564376202993831122833666899216484077797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G003082E0AtanH3 : Rat := ((35296682427448022617456243639329149304095419519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G003082E0AtanH4 : Rat := ((207612595808226257592599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G003082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082E0AtanP1 : Rat := ((19058826448681312225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G003082E0AtanP2 : Rat := ((363238865600954319610815639947934450625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G003082E0AtanP3 : Rat := ((6922906498904464680367520335109144388259826234709471390625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G003082E0AtanP4 : Rat := ((131942473483068155305705923816771093130863113718976695025826371431720562890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G003082E0AtanP5 : Rat := ((2514668703323532058707712250867326073875649842591535238832153727709939687749113053531264150390625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G003082E0AtanP6 : Rat := ((47926634392573672830673655470180787174119413190363322038355186738214630051125760616459850440617022966615371337890625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G003082E0AtanH6_exact : hsum (-q11EdgeS001G003082E0AtanDown ^ 2) 6 0 = q11EdgeS001G003082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge8 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (-19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082E0AtanH5_exact : hsum (-q11EdgeS001G003082E0AtanDown ^ 2) 5 1 = q11EdgeS001G003082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge8 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (-19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19058826448681312225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH6)) = q11EdgeS001G003082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E0AtanDown ^ 2) 5 0 q11EdgeS001G003082E0AtanH6 q11EdgeS001G003082E0AtanH5 q11EdgeS001G003082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_96daa20d3c77be84 : q11EdgeS001G003082E0AtanH4 = N3.frac (207612595808226257592599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanH4_exact : hsum (-q11EdgeS001G003082E0AtanDown ^ 2) 4 2 = q11EdgeS001G003082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge8 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (-19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E0AtanH4 = N3.frac (207612595808226257592599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_96daa20d3c77be84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19058826448681312225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-19058826448681312225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH5) = N3.frac (-19058826448681312225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-19058826448681312225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207612595808226257592599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH5)) = N3.frac (207612595808226257592599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207612595808226257592599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207612595808226257592599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH5)) = q11EdgeS001G003082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E0AtanDown ^ 2) 4 1 q11EdgeS001G003082E0AtanH5 q11EdgeS001G003082E0AtanH4 q11EdgeS001G003082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_339c1dd1f3ae9260 : q11EdgeS001G003082E0AtanH3 = N3.frac (35296682427448022617456243639329149304095419519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanH3_exact : hsum (-q11EdgeS001G003082E0AtanDown ^ 2) 3 3 = q11EdgeS001G003082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge8 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (-19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E0AtanH3 = N3.frac (35296682427448022617456243639329149304095419519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_339c1dd1f3ae9260
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E0AtanH4 = N3.frac (207612595808226257592599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_96daa20d3c77be84
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19058826448681312225 : Int) * (207612595808226257592599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3956852432069205533762014935122188768222775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH4) = N3.frac (-3956852432069205533762014935122188768222775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3956852432069205533762014935122188768222775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35296682427448022617456243639329149304095419519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH4)) = N3.frac (35296682427448022617456243639329149304095419519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35296682427448022617456243639329149304095419519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35296682427448022617456243639329149304095419519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH4)) = q11EdgeS001G003082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E0AtanDown ^ 2) 3 2 q11EdgeS001G003082E0AtanH4 q11EdgeS001G003082E0AtanH3 q11EdgeS001G003082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1b6ad5072ec779af : q11EdgeS001G003082E0AtanH2 = N3.frac (4667447193360853588046827162545564376202993831122833666899216484077797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanH2_exact : hsum (-q11EdgeS001G003082E0AtanDown ^ 2) 2 4 = q11EdgeS001G003082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge8 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (-19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E0AtanH2 = N3.frac (4667447193360853588046827162545564376202993831122833666899216484077797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1b6ad5072ec779af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E0AtanH3 = N3.frac (35296682427448022617456243639329149304095419519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_339c1dd1f3ae9260
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19058826448681312225 : Int) * (35296682427448022617456243639329149304095419519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-672713344598951275846640256117327600928288016464103090396798319775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH3) = N3.frac (-672713344598951275846640256117327600928288016464103090396798319775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-672713344598951275846640256117327600928288016464103090396798319775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667447193360853588046827162545564376202993831122833666899216484077797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH3)) = N3.frac (4667447193360853588046827162545564376202993831122833666899216484077797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667447193360853588046827162545564376202993831122833666899216484077797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667447193360853588046827162545564376202993831122833666899216484077797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH3)) = q11EdgeS001G003082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E0AtanDown ^ 2) 2 3 q11EdgeS001G003082E0AtanH3 q11EdgeS001G003082E0AtanH2 q11EdgeS001G003082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_798af4a7d3672c99 : q11EdgeS001G003082E0AtanH1 = N3.frac (29391915695125813031459864375495601277269261214397071357238048301287656114855833940133365951) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanH1_exact : hsum (-q11EdgeS001G003082E0AtanDown ^ 2) 1 5 = q11EdgeS001G003082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge8 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (-19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E0AtanH1 = N3.frac (29391915695125813031459864375495601277269261214397071357238048301287656114855833940133365951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_798af4a7d3672c99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E0AtanH2 = N3.frac (4667447193360853588046827162545564376202993831122833666899216484077797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1b6ad5072ec779af
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19058826448681312225 : Int) * (4667447193360853588046827162545564376202993831122833666899216484077797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-17791213203329839040820250914795922911313719154883261321229436266223900477339755389433665 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH2) = N3.frac (-17791213203329839040820250914795922911313719154883261321229436266223900477339755389433665) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-17791213203329839040820250914795922911313719154883261321229436266223900477339755389433665 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29391915695125813031459864375495601277269261214397071357238048301287656114855833940133365951 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH2)) = N3.frac (29391915695125813031459864375495601277269261214397071357238048301287656114855833940133365951) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29391915695125813031459864375495601277269261214397071357238048301287656114855833940133365951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29391915695125813031459864375495601277269261214397071357238048301287656114855833940133365951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH2)) = q11EdgeS001G003082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E0AtanDown ^ 2) 1 4 q11EdgeS001G003082E0AtanH2 q11EdgeS001G003082E0AtanH1 q11EdgeS001G003082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d54bdd0aae39074e : q11EdgeS001G003082E0AtanH0 = N3.frac (1666040794678733145952097145952269226926733609426474545825517147868428188632769267895073690494370020017557265837857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanH0_exact : hsum (-q11EdgeS001G003082E0AtanDown ^ 2) 0 6 = q11EdgeS001G003082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge8 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (-19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E0AtanH0 = N3.frac (1666040794678733145952097145952269226926733609426474545825517147868428188632769267895073690494370020017557265837857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d54bdd0aae39074e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E0AtanH1 = N3.frac (29391915695125813031459864375495601277269261214397071357238048301287656114855833940133365951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_798af4a7d3672c99
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19058826448681312225 : Int) * (29391915695125813031459864375495601277269261214397071357238048301287656114855833940133365951 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-560175420227675221570748908541586483926749120434300664239158841916366277360551056957957127410164252400815050975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH1) = N3.frac (-560175420227675221570748908541586483926749120434300664239158841916366277360551056957957127410164252400815050975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-560175420227675221570748908541586483926749120434300664239158841916366277360551056957957127410164252400815050975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666040794678733145952097145952269226926733609426474545825517147868428188632769267895073690494370020017557265837857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH1)) = N3.frac (1666040794678733145952097145952269226926733609426474545825517147868428188632769267895073690494370020017557265837857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666040794678733145952097145952269226926733609426474545825517147868428188632769267895073690494370020017557265837857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666040794678733145952097145952269226926733609426474545825517147868428188632769267895073690494370020017557265837857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082E0AtanDown ^ 2)) * q11EdgeS001G003082E0AtanH1)) = q11EdgeS001G003082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E0AtanDown ^ 2) 0 5 q11EdgeS001G003082E0AtanH1 q11EdgeS001G003082E0AtanH0 q11EdgeS001G003082E0AtanH1_exact hBridge33
theorem q11EdgeS001G003082E0AtanP0_exact : (q11EdgeS001G003082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c15271d8de62eecc : q11EdgeS001G003082E0AtanP1 = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanP1_exact : (q11EdgeS001G003082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G003082E0AtanP1 = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c15271d8de62eecc
  have hBridge2 : q11EdgeS001G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge10 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19058826448681312225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E0AtanP0 * (q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19058826448681312225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (19058826448681312225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E0AtanP0 * (q11EdgeS001G003082E0AtanDown ^ 2)) = q11EdgeS001G003082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0AtanDown ^ 2) 0 q11EdgeS001G003082E0AtanP0 q11EdgeS001G003082E0AtanP1 q11EdgeS001G003082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dee91a9f609f87ba : q11EdgeS001G003082E0AtanP2 = N3.frac (363238865600954319610815639947934450625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanP2_exact : (q11EdgeS001G003082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G003082E0AtanP2 = N3.frac (363238865600954319610815639947934450625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dee91a9f609f87ba
  have hBridge2 : q11EdgeS001G003082E0AtanP1 = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c15271d8de62eecc
  have hBridge3 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge10 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19058826448681312225 : Int) * (19058826448681312225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (363238865600954319610815639947934450625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E0AtanP1 * (q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (363238865600954319610815639947934450625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363238865600954319610815639947934450625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (363238865600954319610815639947934450625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E0AtanP1 * (q11EdgeS001G003082E0AtanDown ^ 2)) = q11EdgeS001G003082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0AtanDown ^ 2) 1 q11EdgeS001G003082E0AtanP1 q11EdgeS001G003082E0AtanP2 q11EdgeS001G003082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7ffe1dbe6f0fe1df : q11EdgeS001G003082E0AtanP3 = N3.frac (6922906498904464680367520335109144388259826234709471390625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanP3_exact : (q11EdgeS001G003082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G003082E0AtanP3 = N3.frac (6922906498904464680367520335109144388259826234709471390625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7ffe1dbe6f0fe1df
  have hBridge2 : q11EdgeS001G003082E0AtanP2 = N3.frac (363238865600954319610815639947934450625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dee91a9f609f87ba
  have hBridge3 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge10 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (363238865600954319610815639947934450625 : Int) * (19058826448681312225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (6922906498904464680367520335109144388259826234709471390625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E0AtanP2 * (q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (6922906498904464680367520335109144388259826234709471390625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6922906498904464680367520335109144388259826234709471390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (6922906498904464680367520335109144388259826234709471390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E0AtanP2 * (q11EdgeS001G003082E0AtanDown ^ 2)) = q11EdgeS001G003082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0AtanDown ^ 2) 2 q11EdgeS001G003082E0AtanP2 q11EdgeS001G003082E0AtanP3 q11EdgeS001G003082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e220101c9a238ac0 : q11EdgeS001G003082E0AtanP4 = N3.frac (131942473483068155305705923816771093130863113718976695025826371431720562890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanP4_exact : (q11EdgeS001G003082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G003082E0AtanP4 = N3.frac (131942473483068155305705923816771093130863113718976695025826371431720562890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e220101c9a238ac0
  have hBridge2 : q11EdgeS001G003082E0AtanP3 = N3.frac (6922906498904464680367520335109144388259826234709471390625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7ffe1dbe6f0fe1df
  have hBridge3 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge10 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6922906498904464680367520335109144388259826234709471390625 : Int) * (19058826448681312225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (131942473483068155305705923816771093130863113718976695025826371431720562890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E0AtanP3 * (q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (131942473483068155305705923816771093130863113718976695025826371431720562890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131942473483068155305705923816771093130863113718976695025826371431720562890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (131942473483068155305705923816771093130863113718976695025826371431720562890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E0AtanP3 * (q11EdgeS001G003082E0AtanDown ^ 2)) = q11EdgeS001G003082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0AtanDown ^ 2) 3 q11EdgeS001G003082E0AtanP3 q11EdgeS001G003082E0AtanP4 q11EdgeS001G003082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_011fb0aa43f1034e : q11EdgeS001G003082E0AtanP5 = N3.frac (2514668703323532058707712250867326073875649842591535238832153727709939687749113053531264150390625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanP5_exact : (q11EdgeS001G003082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G003082E0AtanP5 = N3.frac (2514668703323532058707712250867326073875649842591535238832153727709939687749113053531264150390625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_011fb0aa43f1034e
  have hBridge2 : q11EdgeS001G003082E0AtanP4 = N3.frac (131942473483068155305705923816771093130863113718976695025826371431720562890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e220101c9a238ac0
  have hBridge3 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge10 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131942473483068155305705923816771093130863113718976695025826371431720562890625 : Int) * (19058826448681312225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2514668703323532058707712250867326073875649842591535238832153727709939687749113053531264150390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E0AtanP4 * (q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (2514668703323532058707712250867326073875649842591535238832153727709939687749113053531264150390625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2514668703323532058707712250867326073875649842591535238832153727709939687749113053531264150390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2514668703323532058707712250867326073875649842591535238832153727709939687749113053531264150390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E0AtanP4 * (q11EdgeS001G003082E0AtanDown ^ 2)) = q11EdgeS001G003082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0AtanDown ^ 2) 4 q11EdgeS001G003082E0AtanP4 q11EdgeS001G003082E0AtanP5 q11EdgeS001G003082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a550f4595adee075 : q11EdgeS001G003082E0AtanP6 = N3.frac (47926634392573672830673655470180787174119413190363322038355186738214630051125760616459850440617022966615371337890625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanP6_exact : (q11EdgeS001G003082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G003082E0AtanP6 = N3.frac (47926634392573672830673655470180787174119413190363322038355186738214630051125760616459850440617022966615371337890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a550f4595adee075
  have hBridge2 : q11EdgeS001G003082E0AtanP5 = N3.frac (2514668703323532058707712250867326073875649842591535238832153727709939687749113053531264150390625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_011fb0aa43f1034e
  have hBridge3 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4365641585 : Int) * (4365641585 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19058826448681312225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E0AtanDown ^ 2) = (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanDown) := pow_two q11EdgeS001G003082E0AtanDown
  have hBridge10 : (q11EdgeS001G003082E0AtanDown ^ 2) = N3.frac (19058826448681312225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2514668703323532058707712250867326073875649842591535238832153727709939687749113053531264150390625 : Int) * (19058826448681312225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (47926634392573672830673655470180787174119413190363322038355186738214630051125760616459850440617022966615371337890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E0AtanP5 * (q11EdgeS001G003082E0AtanDown ^ 2)) = N3.frac (47926634392573672830673655470180787174119413190363322038355186738214630051125760616459850440617022966615371337890625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47926634392573672830673655470180787174119413190363322038355186738214630051125760616459850440617022966615371337890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (47926634392573672830673655470180787174119413190363322038355186738214630051125760616459850440617022966615371337890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E0AtanP5 * (q11EdgeS001G003082E0AtanDown ^ 2)) = q11EdgeS001G003082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E0AtanDown ^ 2) 5 q11EdgeS001G003082E0AtanP5 q11EdgeS001G003082E0AtanP6 q11EdgeS001G003082E0AtanP5_exact hBridge19
def q11EdgeS001G003082E0AtanSeries : QI := ⟨((1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Rat) / (9009 * 2 ^ 481)), ((1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G003082E0AtanShifted : QI := ⟨((1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Rat) / (9009 * 2 ^ 481)), ((1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G003082E0AtanPositive : QI := ⟨((8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G003082E0AtanValue : QI := ⟨((1692195432481 : Rat) / 1099511627776), ((1692195432483 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_089f87dd473bbf2e : q11EdgeS001G003082E0AtanSeries.lo = N3.frac (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59e60e998a4edec6 : q11EdgeS001G003082E0AtanSeries.hi = N3.frac (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanSeries_exact : atser q11EdgeS001G003082E0AtanRatio = q11EdgeS001G003082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082E0AtanRatio q11EdgeS001G003082E0AtanDown q11EdgeS001G003082E0AtanUp q11EdgeS001G003082E0AtanH0 q11EdgeS001G003082E0AtanP6 q11EdgeS001G003082E0AtanSeries
    q11EdgeS001G003082E0AtanDown_exact q11EdgeS001G003082E0AtanUp_exact q11EdgeS001G003082E0AtanH0_exact q11EdgeS001G003082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E0AtanDown = N3.frac (4365641585) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G003082E0AtanUp = N3.frac (34925132681) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082E0AtanH0 = N3.frac (1666040794678733145952097145952269226926733609426474545825517147868428188632769267895073690494370020017557265837857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d54bdd0aae39074e
  have hBridge7 : q11EdgeS001G003082E0AtanP6 = N3.frac (47926634392573672830673655470180787174119413190363322038355186738214630051125760616459850440617022966615371337890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a550f4595adee075
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4365641585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4365641585 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (4365641585 : Int) * (1666040794678733145952097145952269226926733609426474545825517147868428188632769267895073690494370020017557265837857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (7273336975555924137086349718329040962187149993529365277199865814865004208881441809632739119861640967765930429860648386483345 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanH0) = N3.frac (7273336975555924137086349718329040962187149993529365277199865814865004208881441809632739119861640967765930429860648386483345) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4365641585 : Int) * (47926634392573672830673655470180787174119413190363322038355186738214630051125760616459850440617022966615371337890625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (209230508133310841285773573884583971955370345979647639949390368224790297606585296611972358566438248521956131812912398681640625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanP6) = N3.frac (209230508133310841285773573884583971955370345979647639949390368224790297606585296611972358566438248521956131812912398681640625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (209230508133310841285773573884583971955370345979647639949390368224790297606585296611972358566438248521956131812912398681640625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (209230508133310841285773573884583971955370345979647639949390368224790297606585296611972358566438248521956131812912398681640625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanP6) / (13 : Rat)) = N3.frac (209230508133310841285773573884583971955370345979647639949390368224790297606585296611972358566438248521956131812912398681640625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((7273336975555924137086349718329040962187149993529365277199865814865004208881441809632739119861640967765930429860648386483345 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (209230508133310841285773573884583971955370345979647639949390368224790297606585296611972358566438248521956131812912398681640625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanH0) - ((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanP6) / (13 : Rat))) = N3.frac (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((7273336975555924137086349718329040962187149993529365277199865814865004208881441809632739119861640967765930429860648386483345 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (209230508133310841285773573884583971955370345979647639949390368224790297606585296611972358566438248521956131812912398681640625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1786062863103052151939885195392830621516241775062002487496541070947303120806762887337700743565238810189116780532499757975755274556297532630811395365 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanH0) + ((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanP6) / (13 : Rat))) = N3.frac (1786062863103052151939885195392830621516241775062002487496541070947303120806762887337700743565238810189116780532499757975755274556297532630811395365) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34925132681 : Int) * 137438953472 - (4365641585 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G003082E0AtanUp - q11EdgeS001G003082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1786062863103052151939885195392830621516241775062002487496541070947303120806762887337700743565238810189116780532499757975755274556297532630811395365 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanH0) + ((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G003082E0AtanUp - q11EdgeS001G003082E0AtanDown)) = N3.frac (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082E0AtanSeries.lo = N3.frac (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_089f87dd473bbf2e
  have hBridge52 : q11EdgeS001G003082E0AtanSeries.hi = N3.frac (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_59e60e998a4edec6
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanH0) - ((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanP6) / (13 : Rat))) = q11EdgeS001G003082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanH0) + ((q11EdgeS001G003082E0AtanDown * q11EdgeS001G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G003082E0AtanUp - q11EdgeS001G003082E0AtanDown)) = q11EdgeS001G003082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1543cbcee9c8d8d8 : q11EdgeS001G003082E0AtanShifted.lo = N3.frac (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3755e9c7af96de1 : q11EdgeS001G003082E0AtanShifted.hi = N3.frac (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanShifted_exact : atanS q11EdgeS001G003082E0AtanReduced = q11EdgeS001G003082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082E0AtanReduced q11EdgeS001G003082E0AtanRatio q11EdgeS001G003082E0AtanIndex q11EdgeS001G003082E0AtanSeries q11EdgeS001G003082E0AtanShifted
    q11EdgeS001G003082E0AtanIndex_exact q11EdgeS001G003082E0AtanRatio_exact q11EdgeS001G003082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E0AtanSeries.lo = N3.frac (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_089f87dd473bbf2e
  have hBridge5 : q11EdgeS001G003082E0AtanSeries.hi = N3.frac (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_59e60e998a4edec6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082E0AtanSeries.lo) = N3.frac (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082E0AtanSeries.hi) = N3.frac (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082E0AtanShifted.lo = N3.frac (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1543cbcee9c8d8d8
  have hBridge17 : q11EdgeS001G003082E0AtanShifted.hi = N3.frac (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3755e9c7af96de1
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082E0AtanSeries.lo) = q11EdgeS001G003082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082E0AtanSeries.hi) = q11EdgeS001G003082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_64ce7b474ba1b812 : q11EdgeS001G003082E0AtanPositive.lo = N3.frac (8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74f91d0a0c34d94e : q11EdgeS001G003082E0AtanPositive.hi = N3.frac (8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E0AtanPositive_exact : atanP q11EdgeS001G003082E0AtanMagnitude = q11EdgeS001G003082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082E0AtanMagnitude q11EdgeS001G003082E0AtanReduced q11EdgeS001G003082E0AtanShifted q11EdgeS001G003082E0AtanPositive
    q11EdgeS001G003082E0AtanReduced_exact q11EdgeS001G003082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E0AtanMagnitude = N3.frac (751947712159329223561) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (751947712159329223561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728062677246829223560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082E0AtanShifted.lo = N3.frac (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1543cbcee9c8d8d8
  have hBridge24 : q11EdgeS001G003082E0AtanShifted.hi = N3.frac (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3755e9c7af96de1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1786062863154209105589722089744071701088609219202564636078041449111958942716281475983119508340595491250681592736694363890996305782885135959500375333 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082E0AtanShifted.hi) = N3.frac (8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1786062863103052151649891711120061795494159601657969102366397771419511491836907836978141391082511589084923091559416345524324075863600948058057489115 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082E0AtanShifted.lo) = N3.frac (8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082E0AtanPositive.lo = N3.frac (8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64ce7b474ba1b812
  have hBridge46 : q11EdgeS001G003082E0AtanPositive.hi = N3.frac (8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_74f91d0a0c34d94e
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082E0AtanShifted.hi) = q11EdgeS001G003082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082E0AtanShifted.lo) = q11EdgeS001G003082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082E0AtanValue_exact : atanI q11EdgeS001G003082E0AtanArgument = q11EdgeS001G003082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082E0AtanArgument q11EdgeS001G003082E0AtanMagnitude q11EdgeS001G003082E0AtanPositive q11EdgeS001G003082E0AtanValue
    q11EdgeS001G003082E0AtanMagnitude_exact q11EdgeS001G003082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E0AtanArgument = N3.frac (751947712159329223561) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (751947712159329223561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751947712159329223561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082E0AtanPositive.lo = N3.frac (8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64ce7b474ba1b812
  have hBridge10 : q11EdgeS001G003082E0AtanPositive.hi = N3.frac (8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_74f91d0a0c34d94e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692195432481 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 377034736776131282973260369417270340363684935630059822010949338023993125564897420726970309403448179342660772226896634757273511161963660070976057393967892858404864 rfl
  have hInt13 : (8255726175870877318883597225202367017089003798454828740042190558246734067908722776835379433507278113039595391656434035060515408941349398201468468173451034870044139 : Int) * 1099511627776 < ((1692195432481 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4987160646257005850151436255950206170349724615469474231427264973435543235180965248581470410677690272839895536991081321187758763636373925821580742606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G003082E0AtanPositive.lo) = N3.frac (1692195432481) 1099511627776 := root129_rdn_cert (1692195432481 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692195432483 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 377034796674128045989886927859180025014296782572302059378283540348437989325497551429501234001928601970722553466426832101763577380001924292857563411404597911093247 rfl
  have hInt17 : (8255726175875756026218217577520365678675728815237271012819417472115174190690502551453302012052691758486601319505466247322522267590032155632316951673640537740913173 : Int) * 1099511627776 ≤ (1692195432483 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4987160586359009087134809697508296485699112768527231994059930771111098371420365117878939486079209850211833755751551123843268697418335661599699236588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G003082E0AtanPositive.hi) = N3.frac (1692195432483) 1099511627776 := root129_rup_cert (1692195432483 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082E0AtanValue.lo = N3.frac (1692195432481) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G003082E0AtanValue.hi = N3.frac (1692195432483) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692195432481 : Int) * 1099511627776 = (1692195432481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082E0AtanPositive.lo) = q11EdgeS001G003082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692195432483 : Int) * 1099511627776 = (1692195432483 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082E0AtanPositive.hi) = q11EdgeS001G003082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082E0 : EV := ⟨⟨((-194664843547 : Rat) / 1099511627776), ((-194664843281 : Rat) / 1099511627776)⟩, ⟨((1929539949839 : Rat) / 2199023255552), ((1929539950059 : Rat) / 2199023255552)⟩, ⟨((1692195432481 : Rat) / 1099511627776), ((1692195432483 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G003082E0AtU_exact : edge q11EdgeS001G003082E0U q11EdgeS001G003082Y = q11EdgeS001G003082E0 := by
  refine q11Edge082_exact q11EdgeS001G003082E0U q11EdgeS001G003082Y q11EdgeS001G003082E0LogArgument q11EdgeS001G003082E0AtanArgument q11EdgeS001G003082E0LogValue q11EdgeS001G003082E0AtanValue q11EdgeS001G003082E0
    q11EdgeS001G003082E0LogArgument_exact q11EdgeS001G003082E0AtanArgument_exact q11EdgeS001G003082E0LogValue_exact q11EdgeS001G003082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E0U = N3.frac (751947712159329223561) (312848121442548445000) := rfl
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
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (751947712159329223561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751947712159329223561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082E0LogValue.lo = N3.frac (1929539949839) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G003082E0LogValue.hi = N3.frac (1929539950059) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929539949839 : Int) * (2199023255552 : Int) = (1929539949839 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.lo) = N3.frac (1929539949839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1929539950059 : Int) * (2199023255552 : Int) = (1929539950059 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.hi) = N3.frac (1929539950059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082E0AtanValue.lo = N3.frac (1692195432481) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G003082E0AtanValue.hi = N3.frac (1692195432483) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929539949839 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269483305713 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.lo) - (1 : Rat)) = N3.frac (-269483305713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751947712159329223561 : Int) * (-269483305713 : Int) * (687960294507920340055375216640000 : Int) = (-202637355196023444517903885503993 : Int) * 312848121442548445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.lo) - (1 : Rat))) = N3.frac (-202637355196023444517903885503993) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (126463289431603003686649856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (1692195432481 : Int) * (126463289431603003686649856 : Int) = (14859612861610927019453125 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082E0AtanValue.lo) = N3.frac (14859612861610927019453125) (126463289431603003686649856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (126463289431603003686649856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-202637355196023444517903885503993 : Int) * 126463289431603003686649856 + (14859612861610927019453125 : Int) * 687960294507920340055375216640000) * (687960294507920340055375216640000 : Int) = (-121801061228860001532078885503993 : Int) * 687960294507920340055375216640000 * 126463289431603003686649856 := rfl
  have hBridge57 : ((q11EdgeS001G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E0AtanValue.lo)) = N3.frac (-121801061228860001532078885503993) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1929539950059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269483305493 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.hi) - (1 : Rat)) = N3.frac (-269483305493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751947712159329223561 : Int) * (-269483305493 : Int) * (687960294507920340055375216640000 : Int) = (-202637355030594947842851456320573 : Int) * 312848121442548445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.hi) - (1 : Rat))) = N3.frac (-202637355030594947842851456320573) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (1692195432483 : Int) * (2149875920337251062673047552 : Int) = (252613418647684322267109375 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082E0AtanValue.hi) = N3.frac (252613418647684322267109375) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-202637355030594947842851456320573 : Int) * 2149875920337251062673047552 + (252613418647684322267109375 : Int) * 687960294507920340055375216640000) * (687960294507920340055375216640000 : Int) = (-121801061063335964717376456320573 : Int) * 687960294507920340055375216640000 * 2149875920337251062673047552 := rfl
  have hBridge77 : ((q11EdgeS001G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E0AtanValue.hi)) = N3.frac (-121801061063335964717376456320573) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687960294507920340055375216640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-194664843547 : Int) * 687960294507920340055375216640000 ≤ (-121801061228860001532078885503993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344253195864744581871557444370432 rfl
  have hInt80 : (-121801061228860001532078885503993 : Int) * 1099511627776 < ((-194664843547 : Int)+1) * 687960294507920340055375216640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343707098643175758183817772269567 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E0AtanValue.lo))) = N3.frac (-194664843547) 1099511627776 := root129_rdn_cert (-194664843547 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687960294507920340055375216640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-194664843281 : Int)-1) * 687960294507920340055375216640000 < (-121801061063335964717376456320573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30378305453872467720615705444351 rfl
  have hInt84 : (-121801061063335964717376456320573 : Int) * 1099511627776 ≤ (-194664843281 : Int) * 687960294507920340055375216640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657581989054047872334759511195648 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E0AtanValue.hi))) = N3.frac (-194664843281) 1099511627776 := root129_rup_cert (-194664843281 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082E0.g.lo = N3.frac (-194664843547) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-194664843547 : Int) * 1099511627776 = (-194664843547 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E0AtanValue.lo))) = q11EdgeS001G003082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082E0.g.hi = N3.frac (-194664843281) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-194664843281 : Int) * 1099511627776 = (-194664843281 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E0AtanValue.hi))) = q11EdgeS001G003082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082E0.l.lo = N3.frac (1929539949839) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929539949839 : Int) * 2199023255552 = (1929539949839 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.lo) = q11EdgeS001G003082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082E0.l.hi = N3.frac (1929539950059) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1929539950059 : Int) * 2199023255552 = (1929539950059 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E0LogValue.hi) = q11EdgeS001G003082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082E0.a.lo = N3.frac (1692195432481) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692195432481 : Int) * 1099511627776 = (1692195432481 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G003082E0AtanValue.lo = q11EdgeS001G003082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082E0.a.hi = N3.frac (1692195432483) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692195432483 : Int) * 1099511627776 = (1692195432483 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G003082E0AtanValue.hi = q11EdgeS001G003082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082E0_exact : edge (q11EdgeS001G003082X) q11EdgeS001G003082Y = q11EdgeS001G003082E0 := by
  rw [q11EdgeS001G003082E0U_exact]
  exact q11EdgeS001G003082E0AtU_exact

end Li2Lean.P0.Q11Data
end
