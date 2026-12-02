/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G006.Coordinates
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
def q11EdgeS003G006082P05U : Rat := ((3804220426008675801277 : Rat) / 2523682768231880802500)
def q11EdgeS003G006082P05LogArgument : Rat := ((14782580061873646087835460837531797994830729 : Rat) / 6368974714670528995052291346568044006250000)
def q11EdgeS003G006082P05AtanArgument : Rat := ((3804220426008675801277 : Rat) / 557213614525000000000)
theorem q11EdgeS003G006082P05U_exact : q11EdgeS003G006082X - pinnedEdge 5 = q11EdgeS003G006082P05U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 32 - (28 : Int) * 5047365536463761605000) * (2523682768231880802500 : Int) = (3804220426008675801277 : Int) * 5047365536463761605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G006082X - pinnedEdge 5) = N3.frac (3804220426008675801277) (2523682768231880802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082P05U = N3.frac (3804220426008675801277) (2523682768231880802500) := rfl
  have hInt9 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3804220426008675801277 : Int) * 2523682768231880802500 = (3804220426008675801277 : Int) * 2523682768231880802500 := rfl
  have hBridge12 : (q11EdgeS003G006082X - pinnedEdge 5) = q11EdgeS003G006082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082P05LogArgument_exact : q11EdgeS003G006082P05U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082P05LogArgument := by
  have hBridge1 : q11EdgeS003G006082P05U = N3.frac (3804220426008675801277) (2523682768231880802500) := rfl
  have hInt2 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3804220426008675801277 : Int) * (3804220426008675801277 : Int) * (6368974714670528995052291346568044006250000 : Int) = (14472093049661630796859835837531797994830729 : Int) * 2523682768231880802500 * 2523682768231880802500 := rfl
  have hBridge6 : (q11EdgeS003G006082P05U * q11EdgeS003G006082P05U) = N3.frac (14472093049661630796859835837531797994830729) (6368974714670528995052291346568044006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05U ^ 2) = (q11EdgeS003G006082P05U * q11EdgeS003G006082P05U) := pow_two q11EdgeS003G006082P05U
  have hBridge8 : (q11EdgeS003G006082P05U ^ 2) = N3.frac (14472093049661630796859835837531797994830729) (6368974714670528995052291346568044006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14472093049661630796859835837531797994830729 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 6368974714670528995052291346568044006250000) * (6368974714670528995052291346568044006250000 : Int) = (14782580061873646087835460837531797994830729 : Int) * 6368974714670528995052291346568044006250000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082P05U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (14782580061873646087835460837531797994830729) (6368974714670528995052291346568044006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082P05LogArgument = N3.frac (14782580061873646087835460837531797994830729) (6368974714670528995052291346568044006250000) := rfl
  have hInt23 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14782580061873646087835460837531797994830729 : Int) * 6368974714670528995052291346568044006250000 = (14782580061873646087835460837531797994830729 : Int) * 6368974714670528995052291346568044006250000 := rfl
  have hBridge26 : ((q11EdgeS003G006082P05U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082P05AtanArgument_exact : q11EdgeS003G006082P05U / q11EdgeS003G006082Y = q11EdgeS003G006082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G006082P05U = N3.frac (3804220426008675801277) (2523682768231880802500) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3804220426008675801277 : Int) * 1009473107292752321 * (557213614525000000000 : Int) = (3804220426008675801277 : Int) * 2523682768231880802500 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082P05U / q11EdgeS003G006082Y) = N3.frac (3804220426008675801277) (557213614525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082P05AtanArgument = N3.frac (3804220426008675801277) (557213614525000000000) := rfl
  have hInt10 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3804220426008675801277 : Int) * 557213614525000000000 = (3804220426008675801277 : Int) * 557213614525000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082P05U / q11EdgeS003G006082Y) = q11EdgeS003G006082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082P05LogK : Int := 1
def q11EdgeS003G006082P05LogDown : Rat := ((637999811379 : Rat) / 549755813888)
def q11EdgeS003G006082P05LogUp : Rat := ((1275999622759 : Rat) / 1099511627776)
def q11EdgeS003G006082P05LogY : Rat := ((88243997491 : Rat) / 1187755625267)
theorem q11EdgeS003G006082P05LogK_exact : logRed q11EdgeS003G006082P05LogArgument = q11EdgeS003G006082P05LogK := by
  have hBridge1 : q11EdgeS003G006082P05LogArgument = N3.frac (14782580061873646087835460837531797994830729) (6368974714670528995052291346568044006250000) := rfl
  have hInt2 : (6368974714670528995052291346568044006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2021847995910046048854748648931690491640631 : Int) * 14782580061873646087835460837531797994830729 + (4692769434872087936199636089050842271511095 : Int) * 6368974714670528995052291346568044006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082P05LogArgument.num = (14782580061873646087835460837531797994830729 : Int) ∧ q11EdgeS003G006082P05LogArgument.den = (6368974714670528995052291346568044006250000 : Nat) := N3.canonical hInt2 (-2021847995910046048854748648931690491640631) (4692769434872087936199636089050842271511095) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14782580061873646087835460837531797994830729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14782580061873646087835460837531797994830729 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14782580061873646087835460837531797994830729 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6368974714670528995052291346568044006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6368974714670528995052291346568044006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6368974714670528995052291346568044006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12737949429341057990104582693136088012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14782580061873646087835460837531797994830729 : Int) * 1 * (12737949429341057990104582693136088012500000 : Int) = (14782580061873646087835460837531797994830729 : Int) * 6368974714670528995052291346568044006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082P05LogArgument / pow2z (1 : Int)) = N3.frac (14782580061873646087835460837531797994830729) (12737949429341057990104582693136088012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12737949429341057990104582693136088012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12737949429341057990104582693136088012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14782580061873646087835460837531797994830729 : Int) * 3 ≤ (4 : Int) * 12737949429341057990104582693136088012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6604057531743293696911948259948958065507813 rfl
  have hBridge42 : (q11EdgeS003G006082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12737949429341057990104582693136088012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12737949429341057990104582693136088012499999 rfl
  have hInt45 : (2 : Int) * 12737949429341057990104582693136088012500000 ≤ (14782580061873646087835460837531797994830729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18871841326938822283297217126323217959492187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G006082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G006082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14782580061873646087835460837531797994830729 : Int) - (Nat.log2 6368974714670528995052291346568044006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G006082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G006082P05LogDown_exact : rdn (q11EdgeS003G006082P05LogArgument / pow2z q11EdgeS003G006082P05LogK) = q11EdgeS003G006082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P05LogArgument = N3.frac (14782580061873646087835460837531797994830729) (6368974714670528995052291346568044006250000) := rfl
  have hInt10 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12737949429341057990104582693136088012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14782580061873646087835460837531797994830729 : Int) * 1 * (12737949429341057990104582693136088012500000 : Int) = (14782580061873646087835460837531797994830729 : Int) * 6368974714670528995052291346568044006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P05LogArgument / pow2z q11EdgeS003G006082P05LogK) = N3.frac (14782580061873646087835460837531797994830729) (12737949429341057990104582693136088012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12737949429341057990104582693136088012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275999622758 : Int) * 12737949429341057990104582693136088012500000 ≤ (14782580061873646087835460837531797994830729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10064034578052604521023507550461687899728704 rfl
  have hInt18 : (14782580061873646087835460837531797994830729 : Int) * 1099511627776 < ((1275999622758 : Int)+1) * 12737949429341057990104582693136088012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2673914851288453469081075142674400112771295 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082P05LogArgument / pow2z q11EdgeS003G006082P05LogK)) = N3.frac (1275999622758) 1099511627776 := root129_rdn_cert (1275999622758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P05LogDown = N3.frac (637999811379) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275999622758 : Int) * 549755813888 = (637999811379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082P05LogArgument / pow2z q11EdgeS003G006082P05LogK)) = q11EdgeS003G006082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P05LogUp_exact : rup (q11EdgeS003G006082P05LogArgument / pow2z q11EdgeS003G006082P05LogK) = q11EdgeS003G006082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P05LogArgument = N3.frac (14782580061873646087835460837531797994830729) (6368974714670528995052291346568044006250000) := rfl
  have hInt10 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12737949429341057990104582693136088012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14782580061873646087835460837531797994830729 : Int) * 1 * (12737949429341057990104582693136088012500000 : Int) = (14782580061873646087835460837531797994830729 : Int) * 6368974714670528995052291346568044006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P05LogArgument / pow2z q11EdgeS003G006082P05LogK) = N3.frac (14782580061873646087835460837531797994830729) (12737949429341057990104582693136088012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12737949429341057990104582693136088012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275999622759 : Int)-1) * 12737949429341057990104582693136088012500000 < (14782580061873646087835460837531797994830729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064034578052604521023507550461687899728703 rfl
  have hInt18 : (14782580061873646087835460837531797994830729 : Int) * 1099511627776 ≤ (1275999622759 : Int) * 12737949429341057990104582693136088012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2673914851288453469081075142674400112771296 rfl
  have hBridge19 : (rup (q11EdgeS003G006082P05LogArgument / pow2z q11EdgeS003G006082P05LogK)) = N3.frac (1275999622759) 1099511627776 := root129_rup_cert (1275999622759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P05LogUp = N3.frac (1275999622759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275999622759 : Int) * 1099511627776 = (1275999622759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082P05LogArgument / pow2z q11EdgeS003G006082P05LogK)) = q11EdgeS003G006082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P05LogY_exact : logCoordinate q11EdgeS003G006082P05LogDown = q11EdgeS003G006082P05LogY := by
  have hBridge1 : q11EdgeS003G006082P05LogDown = N3.frac (637999811379) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((637999811379 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88243997491 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082P05LogDown - (1 : Rat)) = N3.frac (88243997491) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((637999811379 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1187755625267 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082P05LogDown + (1 : Rat)) = N3.frac (1187755625267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88243997491 : Int) * 549755813888 * (1187755625267 : Int) = (88243997491 : Int) * 549755813888 * (1187755625267 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082P05LogDown - (1 : Rat)) / (q11EdgeS003G006082P05LogDown + (1 : Rat))) = N3.frac (88243997491) (1187755625267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082P05LogDown = ((q11EdgeS003G006082P05LogDown - (1 : Rat)) / (q11EdgeS003G006082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082P05LogDown = N3.frac (88243997491) (1187755625267) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt23 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88243997491 : Int) * 1187755625267 = (88243997491 : Int) * 1187755625267 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082P05LogDown = q11EdgeS003G006082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082P05LogH0 : Rat := ((19398813855409785364400954967079667575777502806070505775224651777239568099142982316818444208676994546347234292498370983957452 : Rat) / 19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785)
def q11EdgeS003G006082P05LogH1 : Rat := ((4590292486559077227111948638163982753579220216016252106359902003285178814012816797037081648285463107 : Rat) / 13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065)
def q11EdgeS003G006082P05LogH2 : Rat := ((1953493945065334480469615315604646837167335558651060324299227386913838007392 : Rat) / 9728946485879258412786354944543421996521918658854123442954576147453604371585)
def q11EdgeS003G006082P05LogH3 : Rat := ((197884803621541598033584026210783490906724912728415 : Rat) / 1379245635524200904765833949027192779079386237714053)
def q11EdgeS003G006082P05LogH4 : Rat := ((15588480706726147945689908 : Rat) / 139665579109986810753307611)
def q11EdgeS003G006082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P05LogP1 : Rat := ((7787003093191614295081 : Rat) / 1410763425353402128821289)
def q11EdgeS003G006082P05LogP2 : Rat := ((60637417173375768865954239409145388540796561 : Rat) / 1990253442314864220441318829765068945280499621521)
def q11EdgeS003G006082P05LogP3 : Rat := ((472183755092227425357647686187853841418656480760649761246244016441 : Rat) / 2807776763601517579447721484716716304912530637475937501574192250347360569)
def q11EdgeS003G006082P05LogP4 : Rat := ((3676896361458006618900125865801152447860245837555368506077257833343539851282256389426721 : Rat) / 3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441)
def q11EdgeS003G006082P05LogP5 : Rat := ((28632003340018489435376422090746856863769918200398188728544932417803805177765298286393570055871162366120259401 : Rat) / 5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449)
def q11EdgeS003G006082P05LogP6 : Rat := ((222957498572996609047218502850585399901011007857625368784919457153643536074500053687511285366391925334470400927689556834995478306481 : Rat) / 7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761)
theorem q11EdgeS003G006082P05LogH6_exact : hsum (q11EdgeS003G006082P05LogY ^ 2) 6 0 = q11EdgeS003G006082P05LogH6 := by
  have hBridge1 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt2 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge6 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge8 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082P05LogH5_exact : hsum (q11EdgeS003G006082P05LogY ^ 2) 5 1 = q11EdgeS003G006082P05LogH5 := by
  have hBridge1 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt2 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge6 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge8 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787003093191614295081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1410763425353402128821289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH6)) = q11EdgeS003G006082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 5 0 q11EdgeS003G006082P05LogH6 q11EdgeS003G006082P05LogH5 q11EdgeS003G006082P05LogH6_exact hBridge32
theorem q11EdgeS003G006082P05LogH4_exact : hsum (q11EdgeS003G006082P05LogY ^ 2) 4 2 = q11EdgeS003G006082P05LogH4 := by
  have hBridge1 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt2 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge6 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge8 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P05LogH4 = N3.frac (15588480706726147945689908) (139665579109986810753307611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15518397678887423417034179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787003093191614295081 : Int) * (1 : Int) * (15518397678887423417034179 : Int) = (7787003093191614295081 : Int) * 1410763425353402128821289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH5) = N3.frac (7787003093191614295081) (15518397678887423417034179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15518397678887423417034179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139665579109986810753307611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15518397678887423417034179 + (7787003093191614295081 : Int) * 9) * (139665579109986810753307611 : Int) = (15588480706726147945689908 : Int) * 9 * 15518397678887423417034179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH5)) = N3.frac (15588480706726147945689908) (139665579109986810753307611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139665579109986810753307611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139665579109986810753307611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15588480706726147945689908 : Int) * 139665579109986810753307611 = (15588480706726147945689908 : Int) * 139665579109986810753307611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH5)) = q11EdgeS003G006082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 4 1 q11EdgeS003G006082P05LogH5 q11EdgeS003G006082P05LogH4 q11EdgeS003G006082P05LogH5_exact hBridge32
theorem q11EdgeS003G006082P05LogH3_exact : hsum (q11EdgeS003G006082P05LogY ^ 2) 3 3 = q11EdgeS003G006082P05LogH3 := by
  have hBridge1 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt2 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge6 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge8 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P05LogH3 = N3.frac (197884803621541598033584026210783490906724912728415) (1379245635524200904765833949027192779079386237714053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P05LogH4 = N3.frac (15588480706726147945689908) (139665579109986810753307611) := rfl
  have hInt19 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139665579109986810753307611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197035090789171557823690564146741825582769462530579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787003093191614295081 : Int) * (15588480706726147945689908 : Int) * (197035090789171557823690564146741825582769462530579 : Int) = (121387547481434315699066009148809331993635742548 : Int) * 1410763425353402128821289 * 139665579109986810753307611 := rfl
  have hBridge23 : ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH4) = N3.frac (121387547481434315699066009148809331993635742548) (197035090789171557823690564146741825582769462530579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197035090789171557823690564146741825582769462530579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1379245635524200904765833949027192779079386237714053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197035090789171557823690564146741825582769462530579 + (121387547481434315699066009148809331993635742548 : Int) * 7) * (1379245635524200904765833949027192779079386237714053 : Int) = (197884803621541598033584026210783490906724912728415 : Int) * 7 * 197035090789171557823690564146741825582769462530579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH4)) = N3.frac (197884803621541598033584026210783490906724912728415) (1379245635524200904765833949027192779079386237714053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1379245635524200904765833949027192779079386237714053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1379245635524200904765833949027192779079386237714053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197884803621541598033584026210783490906724912728415 : Int) * 1379245635524200904765833949027192779079386237714053 = (197884803621541598033584026210783490906724912728415 : Int) * 1379245635524200904765833949027192779079386237714053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH4)) = q11EdgeS003G006082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 3 2 q11EdgeS003G006082P05LogH4 q11EdgeS003G006082P05LogH3 q11EdgeS003G006082P05LogH4_exact hBridge32
theorem q11EdgeS003G006082P05LogH2_exact : hsum (q11EdgeS003G006082P05LogY ^ 2) 2 4 = q11EdgeS003G006082P05LogH2 := by
  have hBridge1 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt2 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge6 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge8 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P05LogH2 = N3.frac (1953493945065334480469615315604646837167335558651060324299227386913838007392) (9728946485879258412786354944543421996521918658854123442954576147453604371585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P05LogH3 = N3.frac (197884803621541598033584026210783490906724912728415) (1379245635524200904765833949027192779079386237714053) := rfl
  have hInt19 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1379245635524200904765833949027192779079386237714053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1945789297175851682557270988908684399304383731770824688590915229490720874317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787003093191614295081 : Int) * (197884803621541598033584026210783490906724912728415 : Int) * (1945789297175851682557270988908684399304383731770824688590915229490720874317 : Int) = (1540929577896559582468865339192487572590365376047127141662431484623426615 : Int) * 1410763425353402128821289 * 1379245635524200904765833949027192779079386237714053 := rfl
  have hBridge23 : ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH3) = N3.frac (1540929577896559582468865339192487572590365376047127141662431484623426615) (1945789297175851682557270988908684399304383731770824688590915229490720874317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1945789297175851682557270988908684399304383731770824688590915229490720874317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9728946485879258412786354944543421996521918658854123442954576147453604371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1945789297175851682557270988908684399304383731770824688590915229490720874317 + (1540929577896559582468865339192487572590365376047127141662431484623426615 : Int) * 5) * (9728946485879258412786354944543421996521918658854123442954576147453604371585 : Int) = (1953493945065334480469615315604646837167335558651060324299227386913838007392 : Int) * 5 * 1945789297175851682557270988908684399304383731770824688590915229490720874317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH3)) = N3.frac (1953493945065334480469615315604646837167335558651060324299227386913838007392) (9728946485879258412786354944543421996521918658854123442954576147453604371585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9728946485879258412786354944543421996521918658854123442954576147453604371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9728946485879258412786354944543421996521918658854123442954576147453604371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1953493945065334480469615315604646837167335558651060324299227386913838007392 : Int) * 9728946485879258412786354944543421996521918658854123442954576147453604371585 = (1953493945065334480469615315604646837167335558651060324299227386913838007392 : Int) * 9728946485879258412786354944543421996521918658854123442954576147453604371585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH3)) = q11EdgeS003G006082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 2 3 q11EdgeS003G006082P05LogH3 q11EdgeS003G006082P05LogH2 q11EdgeS003G006082P05LogH3_exact hBridge32
theorem q11EdgeS003G006082P05LogH1_exact : hsum (q11EdgeS003G006082P05LogY ^ 2) 1 5 = q11EdgeS003G006082P05LogH1 := by
  have hBridge1 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt2 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge6 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge8 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P05LogH1 = N3.frac (4590292486559077227111948638163982753579220216016252106359902003285178814012816797037081648285463107) (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P05LogH2 = N3.frac (1953493945065334480469615315604646837167335558651060324299227386913838007392) (9728946485879258412786354944543421996521918658854123442954576147453604371585) := rfl
  have hInt19 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9728946485879258412786354944543421996521918658854123442954576147453604371585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787003093191614295081 : Int) * (1953493945065334480469615315604646837167335558651060324299227386913838007392 : Int) * (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 : Int) = (15211863392754849051725138360098224786733535096776464846957574974702167999118885577326643747238752 : Int) * 1410763425353402128821289 * 9728946485879258412786354944543421996521918658854123442954576147453604371585 := rfl
  have hBridge23 : ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH2) = N3.frac (15211863392754849051725138360098224786733535096776464846957574974702167999118885577326643747238752) (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 + (15211863392754849051725138360098224786733535096776464846957574974702167999118885577326643747238752 : Int) * 3) * (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 : Int) = (4590292486559077227111948638163982753579220216016252106359902003285178814012816797037081648285463107 : Int) * 3 * 13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH2)) = N3.frac (4590292486559077227111948638163982753579220216016252106359902003285178814012816797037081648285463107) (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4590292486559077227111948638163982753579220216016252106359902003285178814012816797037081648285463107 : Int) * 13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 = (4590292486559077227111948638163982753579220216016252106359902003285178814012816797037081648285463107 : Int) * 13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH2)) = q11EdgeS003G006082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 1 4 q11EdgeS003G006082P05LogH2 q11EdgeS003G006082P05LogH1 q11EdgeS003G006082P05LogH2_exact hBridge32
theorem q11EdgeS003G006082P05LogH0_exact : hsum (q11EdgeS003G006082P05LogY ^ 2) 0 6 = q11EdgeS003G006082P05LogH0 := by
  have hBridge1 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt2 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge6 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge8 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P05LogH0 = N3.frac (19398813855409785364400954967079667575777502806070505775224651777239568099142982316818444208676994546347234292498370983957452) (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P05LogH1 = N3.frac (4590292486559077227111948638163982753579220216016252106359902003285178814012816797037081648285463107) (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065) := rfl
  have hInt19 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787003093191614295081 : Int) * (4590292486559077227111948638163982753579220216016252106359902003285178814012816797037081648285463107 : Int) * (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 : Int) = (35744621791489760953774235752774967723094114132057206901873940564158317645019605424832209526355896010600050536507437076667 : Int) * 1410763425353402128821289 * 13725241869498967134180670499411653586377460042758426924538833284931429938041093734379265013614673065 := rfl
  have hBridge23 : ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH1) = N3.frac (35744621791489760953774235752774967723094114132057206901873940564158317645019605424832209526355896010600050536507437076667) (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 + (35744621791489760953774235752774967723094114132057206901873940564158317645019605424832209526355896010600050536507437076667 : Int) * 1) * (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 : Int) = (19398813855409785364400954967079667575777502806070505775224651777239568099142982316818444208676994546347234292498370983957452 : Int) * 1 * 19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH1)) = N3.frac (19398813855409785364400954967079667575777502806070505775224651777239568099142982316818444208676994546347234292498370983957452) (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19398813855409785364400954967079667575777502806070505775224651777239568099142982316818444208676994546347234292498370983957452 : Int) * 19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 = (19398813855409785364400954967079667575777502806070505775224651777239568099142982316818444208676994546347234292498370983957452 : Int) * 19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P05LogY ^ 2) * q11EdgeS003G006082P05LogH1)) = q11EdgeS003G006082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 0 5 q11EdgeS003G006082P05LogH1 q11EdgeS003G006082P05LogH0 q11EdgeS003G006082P05LogH1_exact hBridge32
theorem q11EdgeS003G006082P05LogP0_exact : (q11EdgeS003G006082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P05LogP0 := by
  have hBridge1 : q11EdgeS003G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082P05LogP1_exact : (q11EdgeS003G006082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P05LogP1 := by
  have hBridge1 : q11EdgeS003G006082P05LogP1 = N3.frac (7787003093191614295081) (1410763425353402128821289) := rfl
  have hBridge2 : q11EdgeS003G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt4 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge8 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge10 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7787003093191614295081 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1 * 1410763425353402128821289 := rfl
  have hBridge15 : (q11EdgeS003G006082P05LogP0 * (q11EdgeS003G006082P05LogY ^ 2)) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7787003093191614295081 : Int) * 1410763425353402128821289 = (7787003093191614295081 : Int) * 1410763425353402128821289 := rfl
  have hBridge19 : (q11EdgeS003G006082P05LogP0 * (q11EdgeS003G006082P05LogY ^ 2)) = q11EdgeS003G006082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 0 q11EdgeS003G006082P05LogP0 q11EdgeS003G006082P05LogP1 q11EdgeS003G006082P05LogP0_exact hBridge19
theorem q11EdgeS003G006082P05LogP2_exact : (q11EdgeS003G006082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P05LogP2 := by
  have hBridge1 : q11EdgeS003G006082P05LogP2 = N3.frac (60637417173375768865954239409145388540796561) (1990253442314864220441318829765068945280499621521) := rfl
  have hBridge2 : q11EdgeS003G006082P05LogP1 = N3.frac (7787003093191614295081) (1410763425353402128821289) := rfl
  have hBridge3 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt4 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge8 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge10 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge9.trans hBridge8
  have hInt11 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1990253442314864220441318829765068945280499621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7787003093191614295081 : Int) * (7787003093191614295081 : Int) * (1990253442314864220441318829765068945280499621521 : Int) = (60637417173375768865954239409145388540796561 : Int) * 1410763425353402128821289 * 1410763425353402128821289 := rfl
  have hBridge15 : (q11EdgeS003G006082P05LogP1 * (q11EdgeS003G006082P05LogY ^ 2)) = N3.frac (60637417173375768865954239409145388540796561) (1990253442314864220441318829765068945280499621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1990253442314864220441318829765068945280499621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1990253442314864220441318829765068945280499621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60637417173375768865954239409145388540796561 : Int) * 1990253442314864220441318829765068945280499621521 = (60637417173375768865954239409145388540796561 : Int) * 1990253442314864220441318829765068945280499621521 := rfl
  have hBridge19 : (q11EdgeS003G006082P05LogP1 * (q11EdgeS003G006082P05LogY ^ 2)) = q11EdgeS003G006082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 1 q11EdgeS003G006082P05LogP1 q11EdgeS003G006082P05LogP2 q11EdgeS003G006082P05LogP1_exact hBridge19
theorem q11EdgeS003G006082P05LogP3_exact : (q11EdgeS003G006082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P05LogP3 := by
  have hBridge1 : q11EdgeS003G006082P05LogP3 = N3.frac (472183755092227425357647686187853841418656480760649761246244016441) (2807776763601517579447721484716716304912530637475937501574192250347360569) := rfl
  have hBridge2 : q11EdgeS003G006082P05LogP2 = N3.frac (60637417173375768865954239409145388540796561) (1990253442314864220441318829765068945280499621521) := rfl
  have hBridge3 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt4 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge8 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge10 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge9.trans hBridge8
  have hInt11 : (1990253442314864220441318829765068945280499621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2807776763601517579447721484716716304912530637475937501574192250347360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60637417173375768865954239409145388540796561 : Int) * (7787003093191614295081 : Int) * (2807776763601517579447721484716716304912530637475937501574192250347360569 : Int) = (472183755092227425357647686187853841418656480760649761246244016441 : Int) * 1990253442314864220441318829765068945280499621521 * 1410763425353402128821289 := rfl
  have hBridge15 : (q11EdgeS003G006082P05LogP2 * (q11EdgeS003G006082P05LogY ^ 2)) = N3.frac (472183755092227425357647686187853841418656480760649761246244016441) (2807776763601517579447721484716716304912530637475937501574192250347360569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2807776763601517579447721484716716304912530637475937501574192250347360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2807776763601517579447721484716716304912530637475937501574192250347360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (472183755092227425357647686187853841418656480760649761246244016441 : Int) * 2807776763601517579447721484716716304912530637475937501574192250347360569 = (472183755092227425357647686187853841418656480760649761246244016441 : Int) * 2807776763601517579447721484716716304912530637475937501574192250347360569 := rfl
  have hBridge19 : (q11EdgeS003G006082P05LogP2 * (q11EdgeS003G006082P05LogY ^ 2)) = q11EdgeS003G006082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 2 q11EdgeS003G006082P05LogP2 q11EdgeS003G006082P05LogP3 q11EdgeS003G006082P05LogP2_exact hBridge19
theorem q11EdgeS003G006082P05LogP4_exact : (q11EdgeS003G006082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P05LogP4 := by
  have hBridge1 : q11EdgeS003G006082P05LogP4 = N3.frac (3676896361458006618900125865801152447860245837555368506077257833343539851282256389426721) (3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441) := rfl
  have hBridge2 : q11EdgeS003G006082P05LogP3 = N3.frac (472183755092227425357647686187853841418656480760649761246244016441) (2807776763601517579447721484716716304912530637475937501574192250347360569) := rfl
  have hBridge3 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt4 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge8 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge10 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge9.trans hBridge8
  have hInt11 : (2807776763601517579447721484716716304912530637475937501574192250347360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (472183755092227425357647686187853841418656480760649761246244016441 : Int) * (7787003093191614295081 : Int) * (3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441 : Int) = (3676896361458006618900125865801152447860245837555368506077257833343539851282256389426721 : Int) * 2807776763601517579447721484716716304912530637475937501574192250347360569 * 1410763425353402128821289 := rfl
  have hBridge15 : (q11EdgeS003G006082P05LogP3 * (q11EdgeS003G006082P05LogY ^ 2)) = N3.frac (3676896361458006618900125865801152447860245837555368506077257833343539851282256389426721) (3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3676896361458006618900125865801152447860245837555368506077257833343539851282256389426721 : Int) * 3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441 = (3676896361458006618900125865801152447860245837555368506077257833343539851282256389426721 : Int) * 3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441 := rfl
  have hBridge19 : (q11EdgeS003G006082P05LogP3 * (q11EdgeS003G006082P05LogY ^ 2)) = q11EdgeS003G006082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 3 q11EdgeS003G006082P05LogP3 q11EdgeS003G006082P05LogP4 q11EdgeS003G006082P05LogP3_exact hBridge19
theorem q11EdgeS003G006082P05LogP5_exact : (q11EdgeS003G006082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P05LogP5 := by
  have hBridge1 : q11EdgeS003G006082P05LogP5 = N3.frac (28632003340018489435376422090746856863769918200398188728544932417803805177765298286393570055871162366120259401) (5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449) := rfl
  have hBridge2 : q11EdgeS003G006082P05LogP4 = N3.frac (3676896361458006618900125865801152447860245837555368506077257833343539851282256389426721) (3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441) := rfl
  have hBridge3 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt4 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge8 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge10 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge9.trans hBridge8
  have hInt11 : (3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3676896361458006618900125865801152447860245837555368506077257833343539851282256389426721 : Int) * (7787003093191614295081 : Int) * (5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449 : Int) = (28632003340018489435376422090746856863769918200398188728544932417803805177765298286393570055871162366120259401 : Int) * 3961108764646166561091102597232800457828992797332879343301250587281797961916621568363424246353441 * 1410763425353402128821289 := rfl
  have hBridge15 : (q11EdgeS003G006082P05LogP4 * (q11EdgeS003G006082P05LogY ^ 2)) = N3.frac (28632003340018489435376422090746856863769918200398188728544932417803805177765298286393570055871162366120259401) (5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28632003340018489435376422090746856863769918200398188728544932417803805177765298286393570055871162366120259401 : Int) * 5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449 = (28632003340018489435376422090746856863769918200398188728544932417803805177765298286393570055871162366120259401 : Int) * 5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449 := rfl
  have hBridge19 : (q11EdgeS003G006082P05LogP4 * (q11EdgeS003G006082P05LogY ^ 2)) = q11EdgeS003G006082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 4 q11EdgeS003G006082P05LogP4 q11EdgeS003G006082P05LogP5 q11EdgeS003G006082P05LogP4_exact hBridge19
theorem q11EdgeS003G006082P05LogP6_exact : (q11EdgeS003G006082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P05LogP6 := by
  have hBridge1 : q11EdgeS003G006082P05LogP6 = N3.frac (222957498572996609047218502850585399901011007857625368784919457153643536074500053687511285366391925334470400927689556834995478306481) (7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761) := rfl
  have hBridge2 : q11EdgeS003G006082P05LogP5 = N3.frac (28632003340018489435376422090746856863769918200398188728544932417803805177765298286393570055871162366120259401) (5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449) := rfl
  have hBridge3 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hInt4 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge8 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge10 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge9.trans hBridge8
  have hInt11 : (5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28632003340018489435376422090746856863769918200398188728544932417803805177765298286393570055871162366120259401 : Int) * (7787003093191614295081 : Int) * (7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761 : Int) = (222957498572996609047218502850585399901011007857625368784919457153643536074500053687511285366391925334470400927689556834995478306481 : Int) * 5588187369009609120763977123038064244748747097240533497351451035115558378498690537198733621688496002983155625385819205449 * 1410763425353402128821289 := rfl
  have hBridge15 : (q11EdgeS003G006082P05LogP5 * (q11EdgeS003G006082P05LogY ^ 2)) = N3.frac (222957498572996609047218502850585399901011007857625368784919457153643536074500053687511285366391925334470400927689556834995478306481) (7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222957498572996609047218502850585399901011007857625368784919457153643536074500053687511285366391925334470400927689556834995478306481 : Int) * 7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761 = (222957498572996609047218502850585399901011007857625368784919457153643536074500053687511285366391925334470400927689556834995478306481 : Int) * 7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761 := rfl
  have hBridge19 : (q11EdgeS003G006082P05LogP5 * (q11EdgeS003G006082P05LogY ^ 2)) = q11EdgeS003G006082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05LogY ^ 2) 5 q11EdgeS003G006082P05LogP5 q11EdgeS003G006082P05LogP6 q11EdgeS003G006082P05LogP5_exact hBridge19
def q11EdgeS003G006082P05LogPositive : QI := ⟨((925800844939 : Rat) / 1099511627776), ((231450211235 : Rat) / 274877906944)⟩
theorem q11EdgeS003G006082P05LogPositive_exact : logPos q11EdgeS003G006082P05LogArgument q11EdgeS003G006082P05LogK = q11EdgeS003G006082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082P05LogArgument q11EdgeS003G006082P05LogK q11EdgeS003G006082P05LogDown q11EdgeS003G006082P05LogUp q11EdgeS003G006082P05LogY q11EdgeS003G006082P05LogH0 q11EdgeS003G006082P05LogP6 q11EdgeS003G006082P05LogPositive
    q11EdgeS003G006082P05LogDown_exact q11EdgeS003G006082P05LogUp_exact q11EdgeS003G006082P05LogY_exact q11EdgeS003G006082P05LogH0_exact q11EdgeS003G006082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P05LogDown = N3.frac (637999811379) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082P05LogUp = N3.frac (1275999622759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082P05LogY = N3.frac (88243997491) (1187755625267) := rfl
  have hBridge7 : q11EdgeS003G006082P05LogH0 = N3.frac (19398813855409785364400954967079667575777502806070505775224651777239568099142982316818444208676994546347234292498370983957452) (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785) := rfl
  have hBridge8 : q11EdgeS003G006082P05LogP6 = N3.frac (222957498572996609047218502850585399901011007857625368784919457153643536074500053687511285366391925334470400927689556834995478306481) (7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (637999811379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637999811378 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1187755625267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187755625266 rfl
  have hInt15 : (0 : Int) * 1187755625267 ≤ (88243997491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88243997491 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G006082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88243997491 : Int) * (19398813855409785364400954967079667575777502806070505775224651777239568099142982316818444208676994546347234292498370983957452 : Int) * (22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 : Int) = (1711828881185157136473046390832982173154024009993131171198025181392077138246696970815584157853016187177286026122015409229928595538752932 : Int) * 1187755625267 * 19363069233618295603447180731326892608054408691938448568322777836675409781497962711393611999150638650336634241961863546880785 := rfl
  have hBridge21 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0) = N3.frac (1711828881185157136473046390832982173154024009993131171198025181392077138246696970815584157853016187177286026122015409229928595538752932) (22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1711828881185157136473046390832982173154024009993131171198025181392077138246696970815584157853016187177286026122015409229928595538752932 : Int) * (22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 : Int) = (3423657762370314272946092781665964346308048019986262342396050362784154276493393941631168315706032374354572052244030818459857191077505864 : Int) * 1 * 22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) = N3.frac (3423657762370314272946092781665964346308048019986262342396050362784154276493393941631168315706032374354572052244030818459857191077505864) (22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9363802545638698754731472334417239582547474992480761480047853583782631461923321601923227935335618358945249152248716399955749100542232315482342951076138629187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88243997491 : Int) * (222957498572996609047218502850585399901011007857625368784919457153643536074500053687511285366391925334470400927689556834995478306481 : Int) * (9363802545638698754731472334417239582547474992480761480047853583782631461923321601923227935335618358945249152248716399955749100542232315482342951076138629187 : Int) = (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171 : Int) * 1187755625267 * 7883610354220612333580460914551557285499876455859591880554842711584286084042175946322263855974223577682599025373979988670562131471439864896003761 := rfl
  have hBridge31 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) = N3.frac (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171) (9363802545638698754731472334417239582547474992480761480047853583782631461923321601923227935335618358945249152248716399955749100542232315482342951076138629187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1187755625267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88243997491 : Int) * (88243997491 : Int) * (1410763425353402128821289 : Int) = (7787003093191614295081 : Int) * 1187755625267 * 1187755625267 := rfl
  have hBridge36 : (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) = N3.frac (7787003093191614295081) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G006082P05LogY ^ 2) = (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogY) := pow_two q11EdgeS003G006082P05LogY
  have hBridge38 : (q11EdgeS003G006082P05LogY ^ 2) = N3.frac (7787003093191614295081) (1410763425353402128821289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1410763425353402128821289 - (7787003093191614295081 : Int) * 1) * (1410763425353402128821289 : Int) = (1402976422260210514526208 : Int) * 1 * 1410763425353402128821289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2)) = N3.frac (1402976422260210514526208) (1410763425353402128821289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9363802545638698754731472334417239582547474992480761480047853583782631461923321601923227935335618358945249152248716399955749100542232315482342951076138629187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1410763425353402128821289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9312117083656539480227993787675767398188745461720923921775272266390376638242530953018154598528135995489122628662331257042416274249883314501430389249004273664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1402976422260210514526208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171 : Int) * 1410763425353402128821289 * (9312117083656539480227993787675767398188745461720923921775272266390376638242530953018154598528135995489122628662331257042416274249883314501430389249004273664 : Int) = (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171 : Int) * 9363802545638698754731472334417239582547474992480761480047853583782631461923321601923227935335618358945249152248716399955749100542232315482342951076138629187 * (1402976422260210514526208 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))) = N3.frac (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171) (9312117083656539480227993787675767398188745461720923921775272266390376638242530953018154598528135995489122628662331257042416274249883314501430389249004273664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9312117083656539480227993787675767398188745461720923921775272266390376638242530953018154598528135995489122628662331257042416274249883314501430389249004273664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4656058541828269740113996893837883699094372730860461960887636133195188319121265476509077299264067997744561314331165628521208137124941657250715194624502136832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171 : Int) * (4656058541828269740113996893837883699094372730860461960887636133195188319121265476509077299264067997744561314331165628521208137124941657250715194624502136832 : Int) = (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171 : Int) * 1 * 9312117083656539480227993787675767398188745461720923921775272266390376638242530953018154598528135995489122628662331257042416274249883314501430389249004273664 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2)))) = N3.frac (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171) (4656058541828269740113996893837883699094372730860461960887636133195188319121265476509077299264067997744561314331165628521208137124941657250715194624502136832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G006082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G006082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G006082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G006082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1275999622759 : Int) * 549755813888 - (637999811379 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G006082P05LogUp - q11EdgeS003G006082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275999622758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (637999811379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1275999622758 : Int) = (1 : Int) * 1099511627776 * (637999811379 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G006082P05LogUp - q11EdgeS003G006082P05LogDown) / q11EdgeS003G006082P05LogDown) = N3.frac (1) (1275999622758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4656058541828269740113996893837883699094372730860461960887636133195188319121265476509077299264067997744561314331165628521208137124941657250715194624502136832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3423657762370314272946092781665964346308048019986262342396050362784154276493393941631168315706032374354572052244030818459857191077505864 : Int) * 4656058541828269740113996893837883699094372730860461960887636133195188319121265476509077299264067997744561314331165628521208137124941657250715194624502136832 - (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171 : Int) * 22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595) * (85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920 : Int) = (12707172271146997778256929867847658534142862869485859588734481786672675065605511746869057224163618932026484027004422238434331977529653394795022879560094021769 : Int) * 22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 * 4656058541828269740113996893837883699094372730860461960887636133195188319121265476509077299264067997744561314331165628521208137124941657250715194624502136832 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))))) = N3.frac (12707172271146997778256929867847658534142862869485859588734481786672675065605511746869057224163618932026484027004422238434331977529653394795022879560094021769) (85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G006082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12707172271146997778256929867847658534142862869485859588734481786672675065605511746869057224163618932026484027004422238434331977529653394795022879560094021769 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920) * (8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 : Int) = (6854530290187464964792198451787716557015135833484184809988284459312135628747651632975998200643436402262234954911084377910304412575639041824879845122496075913967567583352889 : Int) * 85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))))) + ((q11EdgeS003G006082P05LogK : Rat) * L2.lo)) = N3.frac (6854530290187464964792198451787716557015135833484184809988284459312135628747651632975998200643436402262234954911084377910304412575639041824879845122496075913967567583352889) (8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4656058541828269740113996893837883699094372730860461960887636133195188319121265476509077299264067997744561314331165628521208137124941657250715194624502136832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (256083219800554835706269829161083603450190500197325407848819987325735357551669601207999251459523739875950872288214109568666447541871791148789335704347617525760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3423657762370314272946092781665964346308048019986262342396050362784154276493393941631168315706032374354572052244030818459857191077505864 : Int) * 4656058541828269740113996893837883699094372730860461960887636133195188319121265476509077299264067997744561314331165628521208137124941657250715194624502136832 + (19674660944675148849114257466075834376746047025751674328274382295703202198866550726680111163906074074937665395276801325774242888673454293039171 : Int) * 22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595) * (256083219800554835706269829161083603450190500197325407848819987325735357551669601207999251459523739875950872288214109568666447541871791148789335704347617525760 : Int) = (38121516813443157547474703869916378170749856950239020831376278044194135378869062592849046993070791608307481749161509858496476380734795351102822718652516374117 : Int) * 22998594404664509191283243230145527664251824556249311561546141958878730949546560548157970285000760683052965984097695805893921155182794595 * 4656058541828269740113996893837883699094372730860461960887636133195188319121265476509077299264067997744561314331165628521208137124941657250715194624502136832 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))))) = N3.frac (38121516813443157547474703869916378170749856950239020831376278044194135378869062592849046993070791608307481749161509858496476380734795351102822718652516374117) (256083219800554835706269829161083603450190500197325407848819987325735357551669601207999251459523739875950872288214109568666447541871791148789335704347617525760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (256083219800554835706269829161083603450190500197325407848819987325735357551669601207999251459523739875950872288214109568666447541871791148789335704347617525760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275999622758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38121516813443157547474703869916378170749856950239020831376278044194135378869062592849046993070791608307481749161509858496476380734795351102822718652516374117 : Int) * 1275999622758 + (1 : Int) * 256083219800554835706269829161083603450190500197325407848819987325735357551669601207999251459523739875950872288214109568666447541871791148789335704347617525760) * (85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920 : Int) = (12707172271214616595111760232162824342933152955147102083535530907398878393359897919103441825514092739135428903202042408510465712218871766198608728397339068279 : Int) * 256083219800554835706269829161083603450190500197325407848819987325735357551669601207999251459523739875950872288214109568666447541871791148789335704347617525760 * 1275999622758 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))))) + ((q11EdgeS003G006082P05LogUp - q11EdgeS003G006082P05LogDown) / q11EdgeS003G006082P05LogDown)) = N3.frac (12707172271214616595111760232162824342933152955147102083535530907398878393359897919103441825514092739135428903202042408510465712218871766198608728397339068279) (85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G006082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12707172271214616595111760232162824342933152955147102083535530907398878393359897919103441825514092739135428903202042408510465712218871766198608728397339068279 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920) * (8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 : Int) = (6854530290193913597694362094440420549924794268229490541693420372600758656266622710705188046733215652805665088732329706498928479130530921344642011274611164398375289284159431 : Int) * 85361073266851611902089943053694534483396833399108469282939995775245119183889867069333083819841246625316957429404703189555482513957263716263111901449205841920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))))) + ((q11EdgeS003G006082P05LogUp - q11EdgeS003G006082P05LogDown) / q11EdgeS003G006082P05LogDown)) + ((q11EdgeS003G006082P05LogK : Rat) * L2.hi)) = N3.frac (6854530290193913597694362094440420549924794268229490541693420372600758656266622710705188046733215652805665088732329706498928479130530921344642011274611164398375289284159431) (8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (925800844939 : Int) * 8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 ≤ (6854530290187464964792198451787716557015135833484184809988284459312135628747651632975998200643436402262234954911084377910304412575639041824879845122496075913967567583352889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981136061950923522165654626220435811503458956801111507985178071015356650561172863499904070170791526660597775881810127357720344122585350954941700704259168043625544222244864 rfl
  have hInt114 : (6854530290187464964792198451787716557015135833484184809988284459312135628747651632975998200643436402262234954911084377910304412575639041824879845122496075913967567583352889 : Int) * 1099511627776 < ((925800844939 : Int)+1) * 8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7159530257595929724722500648523076769692070351432957294175084587604058554811624823013337108326641813919098634240556128360080036007921518958456269633532831956374455777755135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))))) + ((q11EdgeS003G006082P05LogK : Rat) * L2.lo))) = N3.frac (925800844939) 1099511627776 := root129_rdn_cert (925800844939 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((925800844940 : Int)-1) * 8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 < (6854530290193913597694362094440420549924794268229490541693420372600758656266622710705188046733215652805665088732329706498928479130530921344642011274611164398375289284159431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8071482921138741207565804518213743910482839998697831587275472360036489045247722247403996471686990546987560023795846221255451250580361817246773065485666050561025790711955455 rfl
  have hInt118 : (6854530290193913597694362094440420549924794268229490541693420372600758656266622710705188046733215652805665088732329706498928479130530921344642011274611164398375289284159431 : Int) * 1099511627776 ≤ (925800844940 : Int) * 8140666319546853246888155274743512581195529308234068802160262658619415205372797686513241178497433340579696410122366255717800380130506869913397970337792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69183398408112039322350756529768670712689309536237214884790298582926160125075439109244706810442793592136386326520034462349129550145052666624904852125949438974209288044544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))))) + ((q11EdgeS003G006082P05LogUp - q11EdgeS003G006082P05LogDown) / q11EdgeS003G006082P05LogDown)) + ((q11EdgeS003G006082P05LogK : Rat) * L2.hi))) = N3.frac (925800844940) 1099511627776 := root129_rup_cert (925800844940 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G006082P05LogPositive.lo = N3.frac (925800844939) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G006082P05LogPositive.hi = N3.frac (231450211235) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (925800844939 : Int) * 1099511627776 = (925800844939 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))))) + ((q11EdgeS003G006082P05LogK : Rat) * L2.lo))) = q11EdgeS003G006082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (925800844940 : Int) * 274877906944 = (231450211235 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082P05LogY * q11EdgeS003G006082P05LogP6) / ((1 : Rat) - (q11EdgeS003G006082P05LogY ^ 2))))) + ((q11EdgeS003G006082P05LogUp - q11EdgeS003G006082P05LogDown) / q11EdgeS003G006082P05LogDown)) + ((q11EdgeS003G006082P05LogK : Rat) * L2.hi))) = q11EdgeS003G006082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G006082P05LogValue : QI := ⟨((925800844939 : Rat) / 1099511627776), ((231450211235 : Rat) / 274877906944)⟩
theorem q11EdgeS003G006082P05LogValue_exact : logI q11EdgeS003G006082P05LogArgument = q11EdgeS003G006082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082P05LogArgument q11EdgeS003G006082P05LogK q11EdgeS003G006082P05LogPositive q11EdgeS003G006082P05LogValue q11EdgeS003G006082P05LogK_exact q11EdgeS003G006082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P05LogArgument = N3.frac (14782580061873646087835460837531797994830729) (6368974714670528995052291346568044006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6368974714670528995052291346568044006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6368974714670528995052291346568044006249999 rfl
  have hInt7 : (0 : Int) * 6368974714670528995052291346568044006250000 < (14782580061873646087835460837531797994830729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14782580061873646087835460837531797994830728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P05LogPositive.lo = N3.frac (925800844939) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G006082P05LogPositive.hi = N3.frac (231450211235) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G006082P05LogValue.lo = N3.frac (925800844939) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G006082P05LogValue.hi = N3.frac (231450211235) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (925800844939 : Int) * 1099511627776 = (925800844939 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G006082P05LogPositive.lo = q11EdgeS003G006082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (231450211235 : Int) * 274877906944 = (231450211235 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G006082P05LogPositive.hi = q11EdgeS003G006082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082P05AtanMagnitude : Rat := ((3804220426008675801277 : Rat) / 557213614525000000000)
def q11EdgeS003G006082P05AtanReduced : Rat := ((557213614525000000000 : Rat) / 3804220426008675801277)
def q11EdgeS003G006082P05AtanRatio : Rat := ((-92668586347569164781 : Rat) / 927887959915276659124)
def q11EdgeS003G006082P05AtanDown : Rat := ((-109808718963 : Rat) / 1099511627776)
def q11EdgeS003G006082P05AtanUp : Rat := ((-54904359481 : Rat) / 549755813888)
def q11EdgeS003G006082P05AtanIndex : Nat := 1
theorem q11EdgeS003G006082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082P05AtanArgument = q11EdgeS003G006082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082P05AtanArgument = N3.frac (3804220426008675801277) (557213614525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (557213614525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557213614524999999999 rfl
  have hInt5 : (0 : Int) * 557213614525000000000 ≤ (3804220426008675801277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3804220426008675801277 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082P05AtanMagnitude = N3.frac (3804220426008675801277) (557213614525000000000) := rfl
  have hInt8 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3804220426008675801277 : Int) * 557213614525000000000 = (3804220426008675801277 : Int) * 557213614525000000000 := rfl
  have hBridge11 : q11EdgeS003G006082P05AtanArgument = q11EdgeS003G006082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082P05AtanMagnitude = q11EdgeS003G006082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G006082P05AtanMagnitude = N3.frac (3804220426008675801277) (557213614525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (557213614525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557213614524999999999 rfl
  have hInt5 : (1 : Int) * 557213614525000000000 < (3804220426008675801277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3247006811483675801276 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (557213614525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 557213614525000000000 * (3804220426008675801277 : Int) = (557213614525000000000 : Int) * 1 * (3804220426008675801277 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082P05AtanMagnitude) = N3.frac (557213614525000000000) (3804220426008675801277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082P05AtanReduced = N3.frac (557213614525000000000) (3804220426008675801277) := rfl
  have hInt14 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (557213614525000000000 : Int) * 3804220426008675801277 = (557213614525000000000 : Int) * 3804220426008675801277 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082P05AtanMagnitude) = q11EdgeS003G006082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082P05AtanIndex_exact : atIdx q11EdgeS003G006082P05AtanReduced = q11EdgeS003G006082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G006082P05AtanReduced = N3.frac (557213614525000000000) (3804220426008675801277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3804220426008675801277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3804220426008675801276 rfl
  have hInt12 : (1 : Int) * 3804220426008675801277 ≤ (557213614525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 653488490191324198723 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G006082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3804220426008675801277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3804220426008675801276 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (557213614525000000000 : Int) * 8 < (3 : Int) * 3804220426008675801277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6954952361826027403830 rfl
  have hBridge25 : q11EdgeS003G006082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G006082P05AtanIndex]
theorem q11EdgeS003G006082P05AtanRatio_exact : (q11EdgeS003G006082P05AtanReduced - (q11EdgeS003G006082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082P05AtanReduced * ((q11EdgeS003G006082P05AtanIndex : Rat) / 4)) = q11EdgeS003G006082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G006082P05AtanReduced = N3.frac (557213614525000000000) (3804220426008675801277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G006082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G006082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G006082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15216881704034703205108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((557213614525000000000 : Int) * 4 - (1 : Int) * 3804220426008675801277) * (15216881704034703205108 : Int) = (-1575365967908675801277 : Int) * 3804220426008675801277 * 4 := rfl
  have hBridge16 : (q11EdgeS003G006082P05AtanReduced - ((q11EdgeS003G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1575365967908675801277) (15216881704034703205108) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (557213614525000000000 : Int) * (1 : Int) * (3804220426008675801277 : Int) = (139303403631250000000 : Int) * 3804220426008675801277 * 4 := rfl
  have hBridge22 : (q11EdgeS003G006082P05AtanReduced * ((q11EdgeS003G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (139303403631250000000) (3804220426008675801277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3804220426008675801277 + (139303403631250000000 : Int) * 1) * (3804220426008675801277 : Int) = (3943523829639925801277 : Int) * 1 * 3804220426008675801277 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082P05AtanReduced * ((q11EdgeS003G006082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3943523829639925801277) (3804220426008675801277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15216881704034703205108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3804220426008675801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (927887959915276659124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3943523829639925801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1575365967908675801277 : Int) * 3804220426008675801277 * (927887959915276659124 : Int) = (-92668586347569164781 : Int) * 15216881704034703205108 * (3943523829639925801277 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P05AtanReduced - ((q11EdgeS003G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P05AtanReduced * ((q11EdgeS003G006082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-92668586347569164781) (927887959915276659124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082P05AtanRatio = N3.frac (-92668586347569164781) (927887959915276659124) := rfl
  have hInt35 : (927887959915276659124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (927887959915276659124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-92668586347569164781 : Int) * 927887959915276659124 = (-92668586347569164781 : Int) * 927887959915276659124 := rfl
  have hBridge38 : ((q11EdgeS003G006082P05AtanReduced - ((q11EdgeS003G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P05AtanReduced * ((q11EdgeS003G006082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082P05AtanDown_exact : rdn q11EdgeS003G006082P05AtanRatio = q11EdgeS003G006082P05AtanDown := by
  have hBridge1 : q11EdgeS003G006082P05AtanRatio = N3.frac (-92668586347569164781) (927887959915276659124) := rfl
  have hInt2 : 0 < (927887959915276659124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-109808718963 : Int) * 927887959915276659124 ≤ (-92668586347569164781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 771441083038785211356 rfl
  have hInt4 : (-92668586347569164781 : Int) * 1099511627776 < ((-109808718963 : Int)+1) * 927887959915276659124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156446876876491447767 rfl
  have hBridge5 : (rdn q11EdgeS003G006082P05AtanRatio) = N3.frac (-109808718963) 1099511627776 := root129_rdn_cert (-109808718963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109808718963 : Int) * 1099511627776 = (-109808718963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082P05AtanRatio) = q11EdgeS003G006082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082P05AtanUp_exact : rup q11EdgeS003G006082P05AtanRatio = q11EdgeS003G006082P05AtanUp := by
  have hBridge1 : q11EdgeS003G006082P05AtanRatio = N3.frac (-92668586347569164781) (927887959915276659124) := rfl
  have hInt2 : 0 < (927887959915276659124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-109808718962 : Int)-1) * 927887959915276659124 < (-92668586347569164781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771441083038785211355 rfl
  have hInt4 : (-92668586347569164781 : Int) * 1099511627776 ≤ (-109808718962 : Int) * 927887959915276659124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156446876876491447768 rfl
  have hBridge5 : (rup q11EdgeS003G006082P05AtanRatio) = N3.frac (-109808718962) 1099511627776 := root129_rup_cert (-109808718962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P05AtanUp = N3.frac (-54904359481) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109808718962 : Int) * 549755813888 = (-54904359481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082P05AtanRatio) = q11EdgeS003G006082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082P05AtanH0 : Rat := ((990880537213860711658790816533613265925390488876811234361577006284192104518018132409037559556497104364847805442664936525957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G006082P05AtanH1 : Rat := ((817468446743122315825021100242854349306693421941897255198253424770601755530751238834097186684193161 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G006082P05AtanH2 : Rat := ((135085432081144203454397461204084813442997905087544832825542395887171461557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G006082P05AtanH3 : Rat := ((15952819958462844286941830489137414808001189738231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G006082P05AtanH4 : Rat := ((13189662422918264879609615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P05AtanP1 : Rat := ((12057954760295115795369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082P05AtanP2 : Rat := ((145394273001323643419128732345556277481846161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082P05AtanP3 : Rat := ((1753157566255958058985109123056287399385267288399482254262014228409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082P05AtanP4 : Rat := ((21139494621583429345272664697488482291123619126054665546790855865106364195980916870437921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082P05AtanP5 : Rat := ((254899069802554909379901502212385962449803110217499512717222246496947666777348772690541925281819117379253787849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082P05AtanP6 : Rat := ((3073561452120513971442351208802935197287070870381487097275597860403676417748114178555844075017160434245356554742447763660763622671281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082P05AtanH6_exact : hsum (-q11EdgeS003G006082P05AtanDown ^ 2) 6 0 = q11EdgeS003G006082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge8 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (-12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082P05AtanH5_exact : hsum (-q11EdgeS003G006082P05AtanDown ^ 2) 5 1 = q11EdgeS003G006082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge8 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (-12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12057954760295115795369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH6)) = q11EdgeS003G006082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P05AtanDown ^ 2) 5 0 q11EdgeS003G006082P05AtanH6 q11EdgeS003G006082P05AtanH5 q11EdgeS003G006082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4252614ed392aa69 : q11EdgeS003G006082P05AtanH4 = N3.frac (13189662422918264879609615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanH4_exact : hsum (-q11EdgeS003G006082P05AtanDown ^ 2) 4 2 = q11EdgeS003G006082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge8 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (-12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P05AtanH4 = N3.frac (13189662422918264879609615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4252614ed392aa69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12057954760295115795369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12057954760295115795369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH5) = N3.frac (-12057954760295115795369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12057954760295115795369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13189662422918264879609615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH5)) = N3.frac (13189662422918264879609615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13189662422918264879609615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13189662422918264879609615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH5)) = q11EdgeS003G006082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P05AtanDown ^ 2) 4 1 q11EdgeS003G006082P05AtanH5 q11EdgeS003G006082P05AtanH4 q11EdgeS003G006082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e96819ea3000831c : q11EdgeS003G006082P05AtanH3 = N3.frac (15952819958462844286941830489137414808001189738231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanH3_exact : hsum (-q11EdgeS003G006082P05AtanDown ^ 2) 3 3 = q11EdgeS003G006082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge8 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (-12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P05AtanH3 = N3.frac (15952819958462844286941830489137414808001189738231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e96819ea3000831c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P05AtanH4 = N3.frac (13189662422918264879609615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4252614ed392aa69
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12057954760295115795369 : Int) * (13189662422918264879609615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-17671150311012544756957524391671201173438319215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH4) = N3.frac (-17671150311012544756957524391671201173438319215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-17671150311012544756957524391671201173438319215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15952819958462844286941830489137414808001189738231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH4)) = N3.frac (15952819958462844286941830489137414808001189738231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15952819958462844286941830489137414808001189738231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15952819958462844286941830489137414808001189738231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH4)) = q11EdgeS003G006082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P05AtanDown ^ 2) 3 2 q11EdgeS003G006082P05AtanH4 q11EdgeS003G006082P05AtanH3 q11EdgeS003G006082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2723694ac3db1d9 : q11EdgeS003G006082P05AtanH2 = N3.frac (135085432081144203454397461204084813442997905087544832825542395887171461557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanH2_exact : hsum (-q11EdgeS003G006082P05AtanDown ^ 2) 2 4 = q11EdgeS003G006082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge8 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (-12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P05AtanH2 = N3.frac (135085432081144203454397461204084813442997905087544832825542395887171461557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2723694ac3db1d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P05AtanH3 = N3.frac (15952819958462844286941830489137414808001189738231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e96819ea3000831c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12057954760295115795369 : Int) * (15952819958462844286941830489137414808001189738231 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-192358381358277984703289270623982455143670994375565389964256322472052239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH3) = N3.frac (-192358381358277984703289270623982455143670994375565389964256322472052239) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-192358381358277984703289270623982455143670994375565389964256322472052239 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135085432081144203454397461204084813442997905087544832825542395887171461557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH3)) = N3.frac (135085432081144203454397461204084813442997905087544832825542395887171461557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135085432081144203454397461204084813442997905087544832825542395887171461557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135085432081144203454397461204084813442997905087544832825542395887171461557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH3)) = q11EdgeS003G006082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P05AtanDown ^ 2) 2 3 q11EdgeS003G006082P05AtanH3 q11EdgeS003G006082P05AtanH2 q11EdgeS003G006082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4066dba812c70647 : q11EdgeS003G006082P05AtanH1 = N3.frac (817468446743122315825021100242854349306693421941897255198253424770601755530751238834097186684193161) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanH1_exact : hsum (-q11EdgeS003G006082P05AtanDown ^ 2) 1 5 = q11EdgeS003G006082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge8 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (-12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P05AtanH1 = N3.frac (817468446743122315825021100242854349306693421941897255198253424770601755530751238834097186684193161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4066dba812c70647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P05AtanH2 = N3.frac (135085432081144203454397461204084813442997905087544832825542395887171461557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2723694ac3db1d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12057954760295115795369 : Int) * (135085432081144203454397461204084813442997905087544832825542395887171461557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1628854028809355299020752210807738271782606388471353743785864746984279631598457641581072262129533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH2) = N3.frac (-1628854028809355299020752210807738271782606388471353743785864746984279631598457641581072262129533) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1628854028809355299020752210807738271782606388471353743785864746984279631598457641581072262129533 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817468446743122315825021100242854349306693421941897255198253424770601755530751238834097186684193161 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH2)) = N3.frac (817468446743122315825021100242854349306693421941897255198253424770601755530751238834097186684193161) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817468446743122315825021100242854349306693421941897255198253424770601755530751238834097186684193161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817468446743122315825021100242854349306693421941897255198253424770601755530751238834097186684193161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH2)) = q11EdgeS003G006082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P05AtanDown ^ 2) 1 4 q11EdgeS003G006082P05AtanH2 q11EdgeS003G006082P05AtanH1 q11EdgeS003G006082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_106fdd2c7febd7ee : q11EdgeS003G006082P05AtanH0 = N3.frac (990880537213860711658790816533613265925390488876811234361577006284192104518018132409037559556497104364847805442664936525957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanH0_exact : hsum (-q11EdgeS003G006082P05AtanDown ^ 2) 0 6 = q11EdgeS003G006082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge8 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (-12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P05AtanH0 = N3.frac (990880537213860711658790816533613265925390488876811234361577006284192104518018132409037559556497104364847805442664936525957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_106fdd2c7febd7ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P05AtanH1 = N3.frac (817468446743122315825021100242854349306693421941897255198253424770601755530751238834097186684193161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4066dba812c70647
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12057954760295115795369 : Int) * (817468446743122315825021100242854349306693421941897255198253424770601755530751238834097186684193161 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3285665849599095358738064687546305691546241362439818078226845983957229958465727523375901456355960737974915766842848423803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH1) = N3.frac (-3285665849599095358738064687546305691546241362439818078226845983957229958465727523375901456355960737974915766842848423803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3285665849599095358738064687546305691546241362439818078226845983957229958465727523375901456355960737974915766842848423803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990880537213860711658790816533613265925390488876811234361577006284192104518018132409037559556497104364847805442664936525957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH1)) = N3.frac (990880537213860711658790816533613265925390488876811234361577006284192104518018132409037559556497104364847805442664936525957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990880537213860711658790816533613265925390488876811234361577006284192104518018132409037559556497104364847805442664936525957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990880537213860711658790816533613265925390488876811234361577006284192104518018132409037559556497104364847805442664936525957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P05AtanDown ^ 2)) * q11EdgeS003G006082P05AtanH1)) = q11EdgeS003G006082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P05AtanDown ^ 2) 0 5 q11EdgeS003G006082P05AtanH1 q11EdgeS003G006082P05AtanH0 q11EdgeS003G006082P05AtanH1_exact hBridge33
theorem q11EdgeS003G006082P05AtanP0_exact : (q11EdgeS003G006082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6c5c10c67444d015 : q11EdgeS003G006082P05AtanP1 = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanP1_exact : (q11EdgeS003G006082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G006082P05AtanP1 = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c5c10c67444d015
  have hBridge2 : q11EdgeS003G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge10 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12057954760295115795369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P05AtanP0 * (q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12057954760295115795369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12057954760295115795369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P05AtanP0 * (q11EdgeS003G006082P05AtanDown ^ 2)) = q11EdgeS003G006082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05AtanDown ^ 2) 0 q11EdgeS003G006082P05AtanP0 q11EdgeS003G006082P05AtanP1 q11EdgeS003G006082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee5ecff28b7b688b : q11EdgeS003G006082P05AtanP2 = N3.frac (145394273001323643419128732345556277481846161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanP2_exact : (q11EdgeS003G006082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G006082P05AtanP2 = N3.frac (145394273001323643419128732345556277481846161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee5ecff28b7b688b
  have hBridge2 : q11EdgeS003G006082P05AtanP1 = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c5c10c67444d015
  have hBridge3 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge10 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12057954760295115795369 : Int) * (12057954760295115795369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (145394273001323643419128732345556277481846161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P05AtanP1 * (q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (145394273001323643419128732345556277481846161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145394273001323643419128732345556277481846161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (145394273001323643419128732345556277481846161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P05AtanP1 * (q11EdgeS003G006082P05AtanDown ^ 2)) = q11EdgeS003G006082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05AtanDown ^ 2) 1 q11EdgeS003G006082P05AtanP1 q11EdgeS003G006082P05AtanP2 q11EdgeS003G006082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a61cbdb74d6bbf1b : q11EdgeS003G006082P05AtanP3 = N3.frac (1753157566255958058985109123056287399385267288399482254262014228409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanP3_exact : (q11EdgeS003G006082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G006082P05AtanP3 = N3.frac (1753157566255958058985109123056287399385267288399482254262014228409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a61cbdb74d6bbf1b
  have hBridge2 : q11EdgeS003G006082P05AtanP2 = N3.frac (145394273001323643419128732345556277481846161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee5ecff28b7b688b
  have hBridge3 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge10 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145394273001323643419128732345556277481846161 : Int) * (12057954760295115795369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1753157566255958058985109123056287399385267288399482254262014228409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P05AtanP2 * (q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (1753157566255958058985109123056287399385267288399482254262014228409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1753157566255958058985109123056287399385267288399482254262014228409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1753157566255958058985109123056287399385267288399482254262014228409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P05AtanP2 * (q11EdgeS003G006082P05AtanDown ^ 2)) = q11EdgeS003G006082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05AtanDown ^ 2) 2 q11EdgeS003G006082P05AtanP2 q11EdgeS003G006082P05AtanP3 q11EdgeS003G006082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31f26a72ae6dcb08 : q11EdgeS003G006082P05AtanP4 = N3.frac (21139494621583429345272664697488482291123619126054665546790855865106364195980916870437921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanP4_exact : (q11EdgeS003G006082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G006082P05AtanP4 = N3.frac (21139494621583429345272664697488482291123619126054665546790855865106364195980916870437921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31f26a72ae6dcb08
  have hBridge2 : q11EdgeS003G006082P05AtanP3 = N3.frac (1753157566255958058985109123056287399385267288399482254262014228409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a61cbdb74d6bbf1b
  have hBridge3 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge10 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1753157566255958058985109123056287399385267288399482254262014228409 : Int) * (12057954760295115795369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21139494621583429345272664697488482291123619126054665546790855865106364195980916870437921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P05AtanP3 * (q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (21139494621583429345272664697488482291123619126054665546790855865106364195980916870437921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21139494621583429345272664697488482291123619126054665546790855865106364195980916870437921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21139494621583429345272664697488482291123619126054665546790855865106364195980916870437921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P05AtanP3 * (q11EdgeS003G006082P05AtanDown ^ 2)) = q11EdgeS003G006082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05AtanDown ^ 2) 3 q11EdgeS003G006082P05AtanP3 q11EdgeS003G006082P05AtanP4 q11EdgeS003G006082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a36b9b883aac198e : q11EdgeS003G006082P05AtanP5 = N3.frac (254899069802554909379901502212385962449803110217499512717222246496947666777348772690541925281819117379253787849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanP5_exact : (q11EdgeS003G006082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G006082P05AtanP5 = N3.frac (254899069802554909379901502212385962449803110217499512717222246496947666777348772690541925281819117379253787849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a36b9b883aac198e
  have hBridge2 : q11EdgeS003G006082P05AtanP4 = N3.frac (21139494621583429345272664697488482291123619126054665546790855865106364195980916870437921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31f26a72ae6dcb08
  have hBridge3 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge10 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21139494621583429345272664697488482291123619126054665546790855865106364195980916870437921 : Int) * (12057954760295115795369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (254899069802554909379901502212385962449803110217499512717222246496947666777348772690541925281819117379253787849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P05AtanP4 * (q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (254899069802554909379901502212385962449803110217499512717222246496947666777348772690541925281819117379253787849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254899069802554909379901502212385962449803110217499512717222246496947666777348772690541925281819117379253787849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (254899069802554909379901502212385962449803110217499512717222246496947666777348772690541925281819117379253787849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P05AtanP4 * (q11EdgeS003G006082P05AtanDown ^ 2)) = q11EdgeS003G006082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05AtanDown ^ 2) 4 q11EdgeS003G006082P05AtanP4 q11EdgeS003G006082P05AtanP5 q11EdgeS003G006082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_363450e4864d4ab8 : q11EdgeS003G006082P05AtanP6 = N3.frac (3073561452120513971442351208802935197287070870381487097275597860403676417748114178555844075017160434245356554742447763660763622671281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanP6_exact : (q11EdgeS003G006082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G006082P05AtanP6 = N3.frac (3073561452120513971442351208802935197287070870381487097275597860403676417748114178555844075017160434245356554742447763660763622671281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_363450e4864d4ab8
  have hBridge2 : q11EdgeS003G006082P05AtanP5 = N3.frac (254899069802554909379901502212385962449803110217499512717222246496947666777348772690541925281819117379253787849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a36b9b883aac198e
  have hBridge3 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109808718963 : Int) * (-109808718963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12057954760295115795369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P05AtanDown ^ 2) = (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanDown) := pow_two q11EdgeS003G006082P05AtanDown
  have hBridge10 : (q11EdgeS003G006082P05AtanDown ^ 2) = N3.frac (12057954760295115795369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (254899069802554909379901502212385962449803110217499512717222246496947666777348772690541925281819117379253787849 : Int) * (12057954760295115795369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3073561452120513971442351208802935197287070870381487097275597860403676417748114178555844075017160434245356554742447763660763622671281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P05AtanP5 * (q11EdgeS003G006082P05AtanDown ^ 2)) = N3.frac (3073561452120513971442351208802935197287070870381487097275597860403676417748114178555844075017160434245356554742447763660763622671281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3073561452120513971442351208802935197287070870381487097275597860403676417748114178555844075017160434245356554742447763660763622671281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3073561452120513971442351208802935197287070870381487097275597860403676417748114178555844075017160434245356554742447763660763622671281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P05AtanP5 * (q11EdgeS003G006082P05AtanDown ^ 2)) = q11EdgeS003G006082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P05AtanDown ^ 2) 5 q11EdgeS003G006082P05AtanP5 q11EdgeS003G006082P05AtanP6 q11EdgeS003G006082P05AtanP5_exact hBridge19
def q11EdgeS003G006082P05AtanSeries : QI := ⟨((-1710019758941257743872375906945778186956976773856120657335084718657537479126642853534915097014176606014851655032018212574085596603519656716660839196068480303363 : Rat) / (5005 * 2 ^ 520)), ((-1710019758925373514416846578819408427145096570166948057998612365969195083532041496996816030279004142770928075510528003606664225060006509468117850285702142738173 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G006082P05AtanShifted : QI := ⟨((238276190469773780450483981221342163349419625468152397356325074246096602922355287622918083468037870656586363831415334317657609096642144964961833321580692553302052198030052461 : Rat) / (477313995361328125 * 2 ^ 520)), ((238276190471288618620524840483362604541604514039755692910381802262526469633840258302327369048489619674759294598760838030796450685809502308923433096924102984922834383736861587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G006082P05AtanPositive : QI := ⟨((2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G006082P05AtanValue : QI := ⟨((1567197744563 : Rat) / 1099511627776), ((1567197744565 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_353d4bc205d3d55c : q11EdgeS003G006082P05AtanSeries.lo = N3.frac (-1710019758941257743872375906945778186956976773856120657335084718657537479126642853534915097014176606014851655032018212574085596603519656716660839196068480303363) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_716804db7253afce : q11EdgeS003G006082P05AtanSeries.hi = N3.frac (-1710019758925373514416846578819408427145096570166948057998612365969195083532041496996816030279004142770928075510528003606664225060006509468117850285702142738173) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanSeries_exact : atser q11EdgeS003G006082P05AtanRatio = q11EdgeS003G006082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082P05AtanRatio q11EdgeS003G006082P05AtanDown q11EdgeS003G006082P05AtanUp q11EdgeS003G006082P05AtanH0 q11EdgeS003G006082P05AtanP6 q11EdgeS003G006082P05AtanSeries
    q11EdgeS003G006082P05AtanDown_exact q11EdgeS003G006082P05AtanUp_exact q11EdgeS003G006082P05AtanH0_exact q11EdgeS003G006082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P05AtanDown = N3.frac (-109808718963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082P05AtanUp = N3.frac (-54904359481) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082P05AtanH0 = N3.frac (990880537213860711658790816533613265925390488876811234361577006284192104518018132409037559556497104364847805442664936525957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_106fdd2c7febd7ee
  have hBridge7 : q11EdgeS003G006082P05AtanP6 = N3.frac (3073561452120513971442351208802935197287070870381487097275597860403676417748114178555844075017160434245356554742447763660763622671281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_363450e4864d4ab8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-109808718963 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109808718962 rfl
  have hBridge11 : q11EdgeS003G006082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-109808718963 : Int) * (990880537213860711658790816533613265925390488876811234361577006284192104518018132409037559556497104364847805442664936525957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-108807322436823293914767338321144832960929788319106942361611538208543735714522575671442127538650765453922853284120895824753045767622591 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanH0) = N3.frac (-108807322436823293914767338321144832960929788319106942361611538208543735714522575671442127538650765453922853284120895824753045767622591) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G006082P05AtanDown) = N3.frac (109808718963) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-109808718963) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (109808718963 : Int) * (3073561452120513971442351208802935197287070870381487097275597860403676417748114178555844075017160434245356554742447763660763622671281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (337503845711411699097228151643384842728396925239184517262746768410871409488493255156274283234808059526331398907443371326532636711884470660201603 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G006082P05AtanDown) * q11EdgeS003G006082P05AtanP6) = N3.frac (337503845711411699097228151643384842728396925239184517262746768410871409488493255156274283234808059526331398907443371326532636711884470660201603) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (337503845711411699097228151643384842728396925239184517262746768410871409488493255156274283234808059526331398907443371326532636711884470660201603 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (337503845711411699097228151643384842728396925239184517262746768410871409488493255156274283234808059526331398907443371326532636711884470660201603 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G006082P05AtanDown) * q11EdgeS003G006082P05AtanP6) / (13 : Rat)) = N3.frac (337503845711411699097228151643384842728396925239184517262746768410871409488493255156274283234808059526331398907443371326532636711884470660201603) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-108807322436823293914767338321144832960929788319106942361611538208543735714522575671442127538650765453922853284120895824753045767622591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (337503845711411699097228151643384842728396925239184517262746768410871409488493255156274283234808059526331398907443371326532636711884470660201603 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1710019758941257743872375906945778186956976773856120657335084718657537479126642853534915097014176606014851655032018212574085596603519656716660839196068480303363 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanH0) - (((-q11EdgeS003G006082P05AtanDown) * q11EdgeS003G006082P05AtanP6) / (13 : Rat))) = N3.frac (-1710019758941257743872375906945778186956976773856120657335084718657537479126642853534915097014176606014851655032018212574085596603519656716660839196068480303363) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-108807322436823293914767338321144832960929788319106942361611538208543735714522575671442127538650765453922853284120895824753045767622591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (337503845711411699097228151643384842728396925239184517262746768410871409488493255156274283234808059526331398907443371326532636711884470660201603 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1710019758940997865911178119937473321280211367527219791702650546579245164114966482549608957207706274816760852826182937396926865207598226586392688153660125069053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanH0) + (((-q11EdgeS003G006082P05AtanDown) * q11EdgeS003G006082P05AtanP6) / (13 : Rat))) = N3.frac (-1710019758940997865911178119937473321280211367527219791702650546579245164114966482549608957207706274816760852826182937396926865207598226586392688153660125069053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-54904359481 : Int) * 1099511627776 - (-109808718963 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G006082P05AtanUp - q11EdgeS003G006082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1710019758940997865911178119937473321280211367527219791702650546579245164114966482549608957207706274816760852826182937396926865207598226586392688153660125069053 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1710019758925373514416846578819408427145096570166948057998612365969195083532041496996816030279004142770928075510528003606664225060006509468117850285702142738173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanH0) + (((-q11EdgeS003G006082P05AtanDown) * q11EdgeS003G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P05AtanUp - q11EdgeS003G006082P05AtanDown)) = N3.frac (-1710019758925373514416846578819408427145096570166948057998612365969195083532041496996816030279004142770928075510528003606664225060006509468117850285702142738173) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G006082P05AtanSeries.lo = N3.frac (-1710019758941257743872375906945778186956976773856120657335084718657537479126642853534915097014176606014851655032018212574085596603519656716660839196068480303363) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_353d4bc205d3d55c
  have hBridge53 : q11EdgeS003G006082P05AtanSeries.hi = N3.frac (-1710019758925373514416846578819408427145096570166948057998612365969195083532041496996816030279004142770928075510528003606664225060006509468117850285702142738173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_716804db7253afce
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1710019758941257743872375906945778186956976773856120657335084718657537479126642853534915097014176606014851655032018212574085596603519656716660839196068480303363 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1710019758941257743872375906945778186956976773856120657335084718657537479126642853534915097014176606014851655032018212574085596603519656716660839196068480303363 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanH0) - (((-q11EdgeS003G006082P05AtanDown) * q11EdgeS003G006082P05AtanP6) / (13 : Rat))) = q11EdgeS003G006082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1710019758925373514416846578819408427145096570166948057998612365969195083532041496996816030279004142770928075510528003606664225060006509468117850285702142738173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1710019758925373514416846578819408427145096570166948057998612365969195083532041496996816030279004142770928075510528003606664225060006509468117850285702142738173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G006082P05AtanDown * q11EdgeS003G006082P05AtanH0) + (((-q11EdgeS003G006082P05AtanDown) * q11EdgeS003G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P05AtanUp - q11EdgeS003G006082P05AtanDown)) = q11EdgeS003G006082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4c204f8db8d8724d : q11EdgeS003G006082P05AtanShifted.lo = N3.frac (238276190469773780450483981221342163349419625468152397356325074246096602922355287622918083468037870656586363831415334317657609096642144964961833321580692553302052198030052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd2271343f0d6a50 : q11EdgeS003G006082P05AtanShifted.hi = N3.frac (238276190471288618620524840483362604541604514039755692910381802262526469633840258302327369048489619674759294598760838030796450685809502308923433096924102984922834383736861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanShifted_exact : atanS q11EdgeS003G006082P05AtanReduced = q11EdgeS003G006082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082P05AtanReduced q11EdgeS003G006082P05AtanRatio q11EdgeS003G006082P05AtanIndex q11EdgeS003G006082P05AtanSeries q11EdgeS003G006082P05AtanShifted
    q11EdgeS003G006082P05AtanIndex_exact q11EdgeS003G006082P05AtanRatio_exact q11EdgeS003G006082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G006082P05AtanSeries.lo = N3.frac (-1710019758941257743872375906945778186956976773856120657335084718657537479126642853534915097014176606014851655032018212574085596603519656716660839196068480303363) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_353d4bc205d3d55c
  have hBridge9 : q11EdgeS003G006082P05AtanSeries.hi = N3.frac (-1710019758925373514416846578819408427145096570166948057998612365969195083532041496996816030279004142770928075510528003606664225060006509468117850285702142738173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_716804db7253afce
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1710019758941257743872375906945778186956976773856120657335084718657537479126642853534915097014176606014851655032018212574085596603519656716660839196068480303363 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (238276190469773780450483981221342163349419625468152397356325074246096602922355287622918083468037870656586363831415334317657609096642144964961833321580692553302052198030052461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G006082P05AtanSeries.lo) = N3.frac (238276190469773780450483981221342163349419625468152397356325074246096602922355287622918083468037870656586363831415334317657609096642144964961833321580692553302052198030052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1710019758925373514416846578819408427145096570166948057998612365969195083532041496996816030279004142770928075510528003606664225060006509468117850285702142738173 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (238276190471288618620524840483362604541604514039755692910381802262526469633840258302327369048489619674759294598760838030796450685809502308923433096924102984922834383736861587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G006082P05AtanSeries.hi) = N3.frac (238276190471288618620524840483362604541604514039755692910381802262526469633840258302327369048489619674759294598760838030796450685809502308923433096924102984922834383736861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G006082P05AtanShifted.lo = N3.frac (238276190469773780450483981221342163349419625468152397356325074246096602922355287622918083468037870656586363831415334317657609096642144964961833321580692553302052198030052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c204f8db8d8724d
  have hBridge21 : q11EdgeS003G006082P05AtanShifted.hi = N3.frac (238276190471288618620524840483362604541604514039755692910381802262526469633840258302327369048489619674759294598760838030796450685809502308923433096924102984922834383736861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd2271343f0d6a50
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (238276190469773780450483981221342163349419625468152397356325074246096602922355287622918083468037870656586363831415334317657609096642144964961833321580692553302052198030052461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (238276190469773780450483981221342163349419625468152397356325074246096602922355287622918083468037870656586363831415334317657609096642144964961833321580692553302052198030052461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G006082P05AtanSeries.lo) = q11EdgeS003G006082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (238276190471288618620524840483362604541604514039755692910381802262526469633840258302327369048489619674759294598760838030796450685809502308923433096924102984922834383736861587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (238276190471288618620524840483362604541604514039755692910381802262526469633840258302327369048489619674759294598760838030796450685809502308923433096924102984922834383736861587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G006082P05AtanSeries.hi) = q11EdgeS003G006082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G006082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_12b1f6d98c86cafd : q11EdgeS003G006082P05AtanPositive.lo = N3.frac (2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69e0102c0f504d01 : q11EdgeS003G006082P05AtanPositive.hi = N3.frac (2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P05AtanPositive_exact : atanP q11EdgeS003G006082P05AtanMagnitude = q11EdgeS003G006082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082P05AtanMagnitude q11EdgeS003G006082P05AtanReduced q11EdgeS003G006082P05AtanShifted q11EdgeS003G006082P05AtanPositive
    q11EdgeS003G006082P05AtanReduced_exact q11EdgeS003G006082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P05AtanMagnitude = N3.frac (3804220426008675801277) (557213614525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (557213614525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557213614524999999999 rfl
  have hInt7 : (1 : Int) * 557213614525000000000 < (3804220426008675801277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3247006811483675801276 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082P05AtanShifted.lo = N3.frac (238276190469773780450483981221342163349419625468152397356325074246096602922355287622918083468037870656586363831415334317657609096642144964961833321580692553302052198030052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c204f8db8d8724d
  have hBridge24 : q11EdgeS003G006082P05AtanShifted.hi = N3.frac (238276190471288618620524840483362604541604514039755692910381802262526469633840258302327369048489619674759294598760838030796450685809502308923433096924102984922834383736861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd2271343f0d6a50
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (238276190471288618620524840483362604541604514039755692910381802262526469633840258302327369048489619674759294598760838030796450685809502308923433096924102984922834383736861587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P05AtanShifted.hi) = N3.frac (2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (238276190469773780450483981221342163349419625468152397356325074246096602922355287622918083468037870656586363831415334317657609096642144964961833321580692553302052198030052461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P05AtanShifted.lo) = N3.frac (2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082P05AtanPositive.lo = N3.frac (2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12b1f6d98c86cafd
  have hBridge46 : q11EdgeS003G006082P05AtanPositive.hi = N3.frac (2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69e0102c0f504d01
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P05AtanShifted.hi) = q11EdgeS003G006082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P05AtanShifted.lo) = q11EdgeS003G006082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082P05AtanValue_exact : atanI q11EdgeS003G006082P05AtanArgument = q11EdgeS003G006082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082P05AtanArgument q11EdgeS003G006082P05AtanMagnitude q11EdgeS003G006082P05AtanPositive q11EdgeS003G006082P05AtanValue
    q11EdgeS003G006082P05AtanMagnitude_exact q11EdgeS003G006082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P05AtanArgument = N3.frac (3804220426008675801277) (557213614525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (557213614525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557213614524999999999 rfl
  have hInt7 : (0 : Int) * 557213614525000000000 ≤ (3804220426008675801277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3804220426008675801277 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P05AtanPositive.lo = N3.frac (2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12b1f6d98c86cafd
  have hBridge10 : q11EdgeS003G006082P05AtanPositive.hi = N3.frac (2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69e0102c0f504d01
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1567197744563 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 845815211271570990918319059116229363484823999048439298603960620300307313256164729893732083959792851499436905074959274115991815461803817380158165528588881430328577462766665728 rfl
  have hInt13 : (2335209696024322151376471673723903890672776909730458369077149567367764325275571036431962180695942308268204797178778394681451239920827397180754763789588668586575490030946028653 : Int) * 1099511627776 < ((1567197744563 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 792516787980448015023282384145984012199605344996114628532426709431807651844374884825344597249322179154581880330884541424121421439411821843032762529893806569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G006082P05AtanPositive.lo) = N3.frac (1567197744563) 1099511627776 := root129_rdn_cert (1567197744563 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1567197744565 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 873065403185219645266018164045602963500449361227955823897316810123461270401460186370721687526926187890015149911196995660595132340737620224935938514126203779257458715938258943 rfl
  have hInt17 : (2335209696025836989554704192982184426894669805518372731509628442104416961622737943760032041101896755359973111352169473547860175437023973602416929749438157214312226856945251219 : Int) * 1099511627776 ≤ (1567197744565 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 765266596066799360675583279216610412183979982816598103239070519608653694699079428348354993682188842764003635494646819879518104560478018998254989544356484220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G006082P05AtanPositive.hi) = N3.frac (1567197744565) 1099511627776 := root129_rup_cert (1567197744565 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082P05AtanValue.lo = N3.frac (1567197744563) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082P05AtanValue.hi = N3.frac (1567197744565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1567197744563 : Int) * 1099511627776 = (1567197744563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082P05AtanPositive.lo) = q11EdgeS003G006082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1567197744565 : Int) * 1099511627776 = (1567197744565 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082P05AtanPositive.hi) = q11EdgeS003G006082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082P05 : EV := ⟨⟨((-153401355573 : Rat) / 274877906944), ((-613605422289 : Rat) / 1099511627776)⟩, ⟨((925800844939 : Rat) / 2199023255552), ((231450211235 : Rat) / 549755813888)⟩, ⟨((1567197744563 : Rat) / 1099511627776), ((1567197744565 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G006082P05AtU_exact : edge q11EdgeS003G006082P05U q11EdgeS003G006082Y = q11EdgeS003G006082P05 := by
  refine q11Edge082_exact q11EdgeS003G006082P05U q11EdgeS003G006082Y q11EdgeS003G006082P05LogArgument q11EdgeS003G006082P05AtanArgument q11EdgeS003G006082P05LogValue q11EdgeS003G006082P05AtanValue q11EdgeS003G006082P05
    q11EdgeS003G006082P05LogArgument_exact q11EdgeS003G006082P05AtanArgument_exact q11EdgeS003G006082P05LogValue_exact q11EdgeS003G006082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P05U = N3.frac (3804220426008675801277) (2523682768231880802500) := rfl
  have hBridge5 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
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
  have hInt17 : 0 < (2523682768231880802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2523682768231880802499 rfl
  have hInt18 : (0 : Int) * 2523682768231880802500 ≤ (3804220426008675801277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3804220426008675801277 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082P05LogValue.lo = N3.frac (925800844939) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G006082P05LogValue.hi = N3.frac (231450211235) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (925800844939 : Int) * (2199023255552 : Int) = (925800844939 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.lo) = N3.frac (925800844939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (231450211235 : Int) * (549755813888 : Int) = (231450211235 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.hi) = N3.frac (231450211235) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082P05AtanValue.lo = N3.frac (1567197744563) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082P05AtanValue.hi = N3.frac (1567197744565) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((925800844939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1273222410613 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1273222410613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3804220426008675801277 : Int) * (-1273222410613 : Int) * (5549637096977754005149560340480000 : Int) = (-4843618701305980005753901283752801 : Int) * 2523682768231880802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4843618701305980005753901283752801) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1567197744563 : Int) * (8671307964027740633046188032 : Int) = (2728949749760552801804921875 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082P05AtanValue.lo) = N3.frac (2728949749760552801804921875) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4843618701305980005753901283752801 : Int) * 8671307964027740633046188032 + (2728949749760552801804921875 : Int) * 5549637096977754005149560340480000) * (5549637096977754005149560340480000 : Int) = (-3097090861459226212598751283752801 : Int) * 5549637096977754005149560340480000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P05AtanValue.lo)) = N3.frac (-3097090861459226212598751283752801) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((231450211235 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-318305602653 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.hi) - (1 : Rat)) = N3.frac (-318305602653) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2523682768231880802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3804220426008675801277 : Int) * (-318305602653 : Int) * (1387409274244438501287390085120000 : Int) = (-1210904675325543946331973151987881 : Int) * 2523682768231880802500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1210904675325543946331973151987881) (1387409274244438501287390085120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (1567197744565 : Int) * (8671307964027740633046188032 : Int) = (2728949749764035386895703125 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082P05AtanValue.hi) = N3.frac (2728949749764035386895703125) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1210904675325543946331973151987881 : Int) * 8671307964027740633046188032 + (2728949749764035386895703125 : Int) * 1387409274244438501287390085120000) * (1387409274244438501287390085120000 : Int) = (-774272715363298284428660651987881 : Int) * 1387409274244438501287390085120000 * 8671307964027740633046188032 := rfl
  have hBridge77 : ((q11EdgeS003G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P05AtanValue.hi)) = N3.frac (-774272715363298284428660651987881) (1387409274244438501287390085120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5549637096977754005149560340480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-613605422292 : Int) * 5549637096977754005149560340480000 ≤ (-3097090861459226212598751283752801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5175787591629852194353812470759424 rfl
  have hInt80 : (-3097090861459226212598751283752801 : Int) * 1099511627776 < ((-613605422292 : Int)+1) * 5549637096977754005149560340480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373849505347901810795747869720575 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P05AtanValue.lo))) = N3.frac (-613605422292) 1099511627776 := root129_rdn_cert (-613605422292 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1387409274244438501287390085120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-613605422289 : Int)-1) * 1387409274244438501287390085120000 < (-774272715363298284428660651987881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177487345998794217300156789817343 rfl
  have hInt84 : (-774272715363298284428660651987881 : Int) * 1099511627776 ≤ (-613605422289 : Int) * 1387409274244438501287390085120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1209921928245644283987233295302656 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P05AtanValue.hi))) = N3.frac (-613605422289) 1099511627776 := root129_rup_cert (-613605422289 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082P05.g.lo = N3.frac (-153401355573) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-613605422292 : Int) * 274877906944 = (-153401355573 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P05AtanValue.lo))) = q11EdgeS003G006082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082P05.g.hi = N3.frac (-613605422289) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-613605422289 : Int) * 1099511627776 = (-613605422289 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P05AtanValue.hi))) = q11EdgeS003G006082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082P05.l.lo = N3.frac (925800844939) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (925800844939 : Int) * 2199023255552 = (925800844939 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.lo) = q11EdgeS003G006082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082P05.l.hi = N3.frac (231450211235) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (231450211235 : Int) * 549755813888 = (231450211235 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P05LogValue.hi) = q11EdgeS003G006082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082P05.a.lo = N3.frac (1567197744563) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1567197744563 : Int) * 1099511627776 = (1567197744563 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082P05AtanValue.lo = q11EdgeS003G006082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082P05.a.hi = N3.frac (1567197744565) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1567197744565 : Int) * 1099511627776 = (1567197744565 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G006082P05AtanValue.hi = q11EdgeS003G006082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082P05_exact : edge (q11EdgeS003G006082X - pinnedEdge 5) q11EdgeS003G006082Y = q11EdgeS003G006082P05 := by
  rw [q11EdgeS003G006082P05U_exact]
  exact q11EdgeS003G006082P05AtU_exact

end Li2Lean.P0.Q11Data
end
