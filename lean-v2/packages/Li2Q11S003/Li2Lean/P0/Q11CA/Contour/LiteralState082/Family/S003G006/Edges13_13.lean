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
def q11EdgeS003G006082F04U : Rat := ((34738030610510070229429 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082F04LogArgument : Rat := ((1207972718745582703750471321282329752697666041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082F04AtanArgument : Rat := ((34738030610510070229429 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082F04U_exact : q11EdgeS003G006082X + frequencyEdge 4 = q11EdgeS003G006082F04U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 2 + (9 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (34738030610510070229429 : Int) * 5047365536463761605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G006082X + frequencyEdge 4) = N3.frac (34738030610510070229429) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082F04U = N3.frac (34738030610510070229429) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34738030610510070229429 : Int) * 5047365536463761605000 = (34738030610510070229429 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X + frequencyEdge 4) = q11EdgeS003G006082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082F04LogArgument_exact : q11EdgeS003G006082F04U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082F04LogArgument := by
  have hBridge1 : q11EdgeS003G006082F04U = N3.frac (34738030610510070229429) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34738030610510070229429 : Int) * (34738030610510070229429 : Int) * (25475898858682115980209165386272176025000000 : Int) = (1206730770696734642586568821282329752697666041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082F04U * q11EdgeS003G006082F04U) = N3.frac (1206730770696734642586568821282329752697666041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04U ^ 2) = (q11EdgeS003G006082F04U * q11EdgeS003G006082F04U) := pow_two q11EdgeS003G006082F04U
  have hBridge8 : (q11EdgeS003G006082F04U ^ 2) = N3.frac (1206730770696734642586568821282329752697666041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1206730770696734642586568821282329752697666041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (1207972718745582703750471321282329752697666041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082F04U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (1207972718745582703750471321282329752697666041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082F04LogArgument = N3.frac (1207972718745582703750471321282329752697666041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1207972718745582703750471321282329752697666041 : Int) * 25475898858682115980209165386272176025000000 = (1207972718745582703750471321282329752697666041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082F04U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082F04AtanArgument_exact : q11EdgeS003G006082F04U / q11EdgeS003G006082Y = q11EdgeS003G006082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G006082F04U = N3.frac (34738030610510070229429) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34738030610510070229429 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (34738030610510070229429 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082F04U / q11EdgeS003G006082Y) = N3.frac (34738030610510070229429) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082F04AtanArgument = N3.frac (34738030610510070229429) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34738030610510070229429 : Int) * 1114427229050000000000 = (34738030610510070229429 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082F04U / q11EdgeS003G006082Y) = q11EdgeS003G006082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082F04LogK : Int := 6
def q11EdgeS003G006082F04LogDown : Rat := ((407302866937 : Rat) / 549755813888)
def q11EdgeS003G006082F04LogUp : Rat := ((814605733875 : Rat) / 1099511627776)
def q11EdgeS003G006082F04LogY : Rat := ((-142452946951 : Rat) / 957058680825)
theorem q11EdgeS003G006082F04LogK_exact : logRed q11EdgeS003G006082F04LogArgument = q11EdgeS003G006082F04LogK := by
  have hBridge1 : q11EdgeS003G006082F04LogArgument = N3.frac (1207972718745582703750471321282329752697666041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8864125150109592216227586537573794743088439 : Int) * 1207972718745582703750471321282329752697666041 + (420303967144611767581178074929375958375780294 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082F04LogArgument.num = (1207972718745582703750471321282329752697666041 : Int) ∧ q11EdgeS003G006082F04LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (-8864125150109592216227586537573794743088439) (420303967144611767581178074929375958375780294) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1207972718745582703750471321282329752697666041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1207972718745582703750471321282329752697666041 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1207972718745582703750471321282329752697666041 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (815228763477827711366693292360709632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1207972718745582703750471321282329752697666041 : Int) * 1 * (815228763477827711366693292360709632800000000 : Int) = (1207972718745582703750471321282329752697666041 : Int) * 25475898858682115980209165386272176025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082F04LogArgument / pow2z (5 : Int)) = N3.frac (1207972718745582703750471321282329752697666041) (815228763477827711366693292360709632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (815228763477827711366693292360709632800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815228763477827711366693292360709632799999999 rfl
  have hInt41 : (4 : Int) * 815228763477827711366693292360709632800000000 < (1207972718745582703750471321282329752697666041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363003102325437265784640794404150726892998122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G006082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G006082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1207972718745582703750471321282329752697666041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G006082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G006082F04LogDown_exact : rdn (q11EdgeS003G006082F04LogArgument / pow2z q11EdgeS003G006082F04LogK) = q11EdgeS003G006082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F04LogArgument = N3.frac (1207972718745582703750471321282329752697666041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1630457526955655422733386584721419265600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1207972718745582703750471321282329752697666041 : Int) * 1 * (1630457526955655422733386584721419265600000000 : Int) = (1207972718745582703750471321282329752697666041 : Int) * 25475898858682115980209165386272176025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F04LogArgument / pow2z q11EdgeS003G006082F04LogK) = N3.frac (1207972718745582703750471321282329752697666041) (1630457526955655422733386584721419265600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1630457526955655422733386584721419265600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814605733874 : Int) * 1630457526955655422733386584721419265600000000 ≤ (1207972718745582703750471321282329752697666041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 857044719913820702001641353276193001547554816 rfl
  have hInt18 : (1207972718745582703750471321282329752697666041 : Int) * 1099511627776 < ((814605733874 : Int)+1) * 1630457526955655422733386584721419265600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773412807041834720731745231445226264052445183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082F04LogArgument / pow2z q11EdgeS003G006082F04LogK)) = N3.frac (814605733874) 1099511627776 := root129_rdn_cert (814605733874 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F04LogDown = N3.frac (407302866937) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814605733874 : Int) * 549755813888 = (407302866937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082F04LogArgument / pow2z q11EdgeS003G006082F04LogK)) = q11EdgeS003G006082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F04LogUp_exact : rup (q11EdgeS003G006082F04LogArgument / pow2z q11EdgeS003G006082F04LogK) = q11EdgeS003G006082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F04LogArgument = N3.frac (1207972718745582703750471321282329752697666041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1630457526955655422733386584721419265600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1207972718745582703750471321282329752697666041 : Int) * 1 * (1630457526955655422733386584721419265600000000 : Int) = (1207972718745582703750471321282329752697666041 : Int) * 25475898858682115980209165386272176025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F04LogArgument / pow2z q11EdgeS003G006082F04LogK) = N3.frac (1207972718745582703750471321282329752697666041) (1630457526955655422733386584721419265600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1630457526955655422733386584721419265600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814605733875 : Int)-1) * 1630457526955655422733386584721419265600000000 < (1207972718745582703750471321282329752697666041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 857044719913820702001641353276193001547554815 rfl
  have hInt18 : (1207972718745582703750471321282329752697666041 : Int) * 1099511627776 ≤ (814605733875 : Int) * 1630457526955655422733386584721419265600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773412807041834720731745231445226264052445184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082F04LogArgument / pow2z q11EdgeS003G006082F04LogK)) = N3.frac (814605733875) 1099511627776 := root129_rup_cert (814605733875 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F04LogUp = N3.frac (814605733875) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814605733875 : Int) * 1099511627776 = (814605733875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082F04LogArgument / pow2z q11EdgeS003G006082F04LogK)) = q11EdgeS003G006082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F04LogY_exact : logCoordinate q11EdgeS003G006082F04LogDown = q11EdgeS003G006082F04LogY := by
  have hBridge1 : q11EdgeS003G006082F04LogDown = N3.frac (407302866937) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((407302866937 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-142452946951 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082F04LogDown - (1 : Rat)) = N3.frac (-142452946951) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((407302866937 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957058680825 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082F04LogDown + (1 : Rat)) = N3.frac (957058680825) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142452946951 : Int) * 549755813888 * (957058680825 : Int) = (-142452946951 : Int) * 549755813888 * (957058680825 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082F04LogDown - (1 : Rat)) / (q11EdgeS003G006082F04LogDown + (1 : Rat))) = N3.frac (-142452946951) (957058680825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082F04LogDown = ((q11EdgeS003G006082F04LogDown - (1 : Rat)) / (q11EdgeS003G006082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082F04LogDown = N3.frac (-142452946951) (957058680825) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt23 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142452946951 : Int) * 957058680825 = (-142452946951 : Int) * 957058680825 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082F04LogDown = q11EdgeS003G006082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082F04LogH0 : Rat := ((7145239473612606437926423228504063600771902824240469023521536843828589645675391115681591004091329254024425019538336663876 : Rat) / 7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875)
def q11EdgeS003G006082F04LogH1 : Rat := ((2615812787106698973679696048883986224560417142785346318891157707687095088575985223425817313580601 : Rat) / 7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875)
def q11EdgeS003G006082F04LogH2 : Rat := ((1717875009562694500108364361325429312235506797574111347382822297314988576 : Rat) / 8453257256230729807927846351757376053860459701800563359205425112060546875)
def q11EdgeS003G006082F04LogH3 : Rat := ((9390745136806843409233805408351026165066281339607 : Rat) / 64601855554089346655391159149613912819127780078125)
def q11EdgeS003G006082F04LogH4 : Rat := ((1139801120313622359028276 : Rat) / 10075574503967381449486875)
def q11EdgeS003G006082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F04LogP1 : Rat := ((20292842095024420196401 : Rat) / 915961318542489222680625)
def q11EdgeS003G006082F04LogP2 : Rat := ((411799440293595099403989356946182263413352801 : Rat) / 838985137066095411108976092852128737910750390625)
def q11EdgeS003G006082F04LogP3 : Rat := ((8356581016697362015280776098999284622676403569678654887046323469201 : Rat) / 768477932384611800720713304705216004896405427436414850836856828369140625)
def q11EdgeS003G006082F04LogP4 : Rat := ((169578779026118195128812384306834324081431183072027530468270993351587658505997864094545601 : Rat) / 703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625)
def q11EdgeS003G006082F04LogP5 : Rat := ((3441235385444055561644647485452730207829192904130328320693209374575877360769535402343768217947549404609270582001 : Rat) / 644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625)
def q11EdgeS003G006082F04LogP6 : Rat := ((69832446288626716612835984697644382348279510796888080350913996958733927563575686907501262941111922435547894023252251134372815995578401 : Rat) / 590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625)
theorem q11EdgeS003G006082F04LogH6_exact : hsum (q11EdgeS003G006082F04LogY ^ 2) 6 0 = q11EdgeS003G006082F04LogH6 := by
  have hBridge1 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt2 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge6 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge8 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082F04LogH5_exact : hsum (q11EdgeS003G006082F04LogY ^ 2) 5 1 = q11EdgeS003G006082F04LogH5 := by
  have hBridge1 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt2 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge6 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge8 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20292842095024420196401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 915961318542489222680625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH6)) = q11EdgeS003G006082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 5 0 q11EdgeS003G006082F04LogH6 q11EdgeS003G006082F04LogH5 q11EdgeS003G006082F04LogH6_exact hBridge32
theorem q11EdgeS003G006082F04LogH4_exact : hsum (q11EdgeS003G006082F04LogY ^ 2) 4 2 = q11EdgeS003G006082F04LogH4 := by
  have hBridge1 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt2 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge6 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge8 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F04LogH4 = N3.frac (1139801120313622359028276) (10075574503967381449486875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10075574503967381449486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20292842095024420196401 : Int) * (1 : Int) * (10075574503967381449486875 : Int) = (20292842095024420196401 : Int) * 915961318542489222680625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH5) = N3.frac (20292842095024420196401) (10075574503967381449486875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10075574503967381449486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10075574503967381449486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10075574503967381449486875 + (20292842095024420196401 : Int) * 9) * (10075574503967381449486875 : Int) = (1139801120313622359028276 : Int) * 9 * 10075574503967381449486875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH5)) = N3.frac (1139801120313622359028276) (10075574503967381449486875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10075574503967381449486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10075574503967381449486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1139801120313622359028276 : Int) * 10075574503967381449486875 = (1139801120313622359028276 : Int) * 10075574503967381449486875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH5)) = q11EdgeS003G006082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 4 1 q11EdgeS003G006082F04LogH5 q11EdgeS003G006082F04LogH4 q11EdgeS003G006082F04LogH5_exact hBridge32
theorem q11EdgeS003G006082F04LogH3_exact : hsum (q11EdgeS003G006082F04LogY ^ 2) 3 3 = q11EdgeS003G006082F04LogH3 := by
  have hBridge1 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt2 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge6 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge8 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F04LogH3 = N3.frac (9390745136806843409233805408351026165066281339607) (64601855554089346655391159149613912819127780078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F04LogH4 = N3.frac (1139801120313622359028276) (10075574503967381449486875) := rfl
  have hInt19 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10075574503967381449486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9228836507727049522198737021373416117018254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20292842095024420196401 : Int) * (1139801120313622359028276 : Int) * (9228836507727049522198737021373416117018254296875 : Int) = (23129804154256269576438340996801435435432434676 : Int) * 915961318542489222680625 * 10075574503967381449486875 := rfl
  have hBridge23 : ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH4) = N3.frac (23129804154256269576438340996801435435432434676) (9228836507727049522198737021373416117018254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9228836507727049522198737021373416117018254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64601855554089346655391159149613912819127780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9228836507727049522198737021373416117018254296875 + (23129804154256269576438340996801435435432434676 : Int) * 7) * (64601855554089346655391159149613912819127780078125 : Int) = (9390745136806843409233805408351026165066281339607 : Int) * 7 * 9228836507727049522198737021373416117018254296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH4)) = N3.frac (9390745136806843409233805408351026165066281339607) (64601855554089346655391159149613912819127780078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64601855554089346655391159149613912819127780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64601855554089346655391159149613912819127780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9390745136806843409233805408351026165066281339607 : Int) * 64601855554089346655391159149613912819127780078125 = (9390745136806843409233805408351026165066281339607 : Int) * 64601855554089346655391159149613912819127780078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH4)) = q11EdgeS003G006082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 3 2 q11EdgeS003G006082F04LogH4 q11EdgeS003G006082F04LogH3 q11EdgeS003G006082F04LogH4_exact hBridge32
theorem q11EdgeS003G006082F04LogH2_exact : hsum (q11EdgeS003G006082F04LogY ^ 2) 2 4 = q11EdgeS003G006082F04LogH2 := by
  have hBridge1 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt2 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge6 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge8 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F04LogH2 = N3.frac (1717875009562694500108364361325429312235506797574111347382822297314988576) (8453257256230729807927846351757376053860459701800563359205425112060546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F04LogH3 = N3.frac (9390745136806843409233805408351026165066281339607) (64601855554089346655391159149613912819127780078125) := rfl
  have hInt19 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64601855554089346655391159149613912819127780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8453257256230729807927846351757376053860459701800563359205425112060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20292842095024420196401 : Int) * (9390745136806843409233805408351026165066281339607 : Int) * (8453257256230729807927846351757376053860459701800563359205425112060546875 : Int) = (27223558316548538522795090973954101463414857213998675541737274902879201 : Int) * 915961318542489222680625 * 64601855554089346655391159149613912819127780078125 := rfl
  have hBridge23 : ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH3) = N3.frac (27223558316548538522795090973954101463414857213998675541737274902879201) (8453257256230729807927846351757376053860459701800563359205425112060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8453257256230729807927846351757376053860459701800563359205425112060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8453257256230729807927846351757376053860459701800563359205425112060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8453257256230729807927846351757376053860459701800563359205425112060546875 + (27223558316548538522795090973954101463414857213998675541737274902879201 : Int) * 5) * (8453257256230729807927846351757376053860459701800563359205425112060546875 : Int) = (1717875009562694500108364361325429312235506797574111347382822297314988576 : Int) * 5 * 8453257256230729807927846351757376053860459701800563359205425112060546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH3)) = N3.frac (1717875009562694500108364361325429312235506797574111347382822297314988576) (8453257256230729807927846351757376053860459701800563359205425112060546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8453257256230729807927846351757376053860459701800563359205425112060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8453257256230729807927846351757376053860459701800563359205425112060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1717875009562694500108364361325429312235506797574111347382822297314988576 : Int) * 8453257256230729807927846351757376053860459701800563359205425112060546875 = (1717875009562694500108364361325429312235506797574111347382822297314988576 : Int) * 8453257256230729807927846351757376053860459701800563359205425112060546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH3)) = q11EdgeS003G006082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 2 3 q11EdgeS003G006082F04LogH3 q11EdgeS003G006082F04LogH2 q11EdgeS003G006082F04LogH3_exact hBridge32
theorem q11EdgeS003G006082F04LogH1_exact : hsum (q11EdgeS003G006082F04LogY ^ 2) 1 5 = q11EdgeS003G006082F04LogH1 := by
  have hBridge1 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt2 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge6 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge8 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F04LogH1 = N3.frac (2615812787106698973679696048883986224560417142785346318891157707687095088575985223425817313580601) (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F04LogH2 = N3.frac (1717875009562694500108364361325429312235506797574111347382822297314988576) (8453257256230729807927846351757376053860459701800563359205425112060546875) := rfl
  have hInt19 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8453257256230729807927846351757376053860459701800563359205425112060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20292842095024420196401 : Int) * (1717875009562694500108364361325429312235506797574111347382822297314988576 : Int) * (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 : Int) = (34860566308044325338549889125917870714766026807951004060749834744314336907331020755986991314976 : Int) * 915961318542489222680625 * 8453257256230729807927846351757376053860459701800563359205425112060546875 := rfl
  have hBridge23 : ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH2) = N3.frac (34860566308044325338549889125917870714766026807951004060749834744314336907331020755986991314976) (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 + (34860566308044325338549889125917870714766026807951004060749834744314336907331020755986991314976 : Int) * 3) * (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 : Int) = (2615812787106698973679696048883986224560417142785346318891157707687095088575985223425817313580601 : Int) * 3 * 7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH2)) = N3.frac (2615812787106698973679696048883986224560417142785346318891157707687095088575985223425817313580601) (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2615812787106698973679696048883986224560417142785346318891157707687095088575985223425817313580601 : Int) * 7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 = (2615812787106698973679696048883986224560417142785346318891157707687095088575985223425817313580601 : Int) * 7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH2)) = q11EdgeS003G006082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 1 4 q11EdgeS003G006082F04LogH2 q11EdgeS003G006082F04LogH1 q11EdgeS003G006082F04LogH2_exact hBridge32
theorem q11EdgeS003G006082F04LogH0_exact : hsum (q11EdgeS003G006082F04LogY ^ 2) 0 6 = q11EdgeS003G006082F04LogH0 := by
  have hBridge1 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt2 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge6 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge8 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F04LogH0 = N3.frac (7145239473612606437926423228504063600771902824240469023521536843828589645675391115681591004091329254024425019538336663876) (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F04LogH1 = N3.frac (2615812787106698973679696048883986224560417142785346318891157707687095088575985223425817313580601) (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875) := rfl
  have hInt19 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20292842095024420196401 : Int) * (2615812787106698973679696048883986224560417142785346318891157707687095088575985223425817313580601 : Int) * (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 : Int) = (53082275838901972851590025817078176736339486506341645205665084271128512749486490357549593741376367473050679480963617001 : Int) * 915961318542489222680625 * 7742856662395963945023438479274205061536953347932185944491223618828342255005962608009490966796875 := rfl
  have hBridge23 : ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH1) = N3.frac (53082275838901972851590025817078176736339486506341645205665084271128512749486490357549593741376367473050679480963617001) (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 + (53082275838901972851590025817078176736339486506341645205665084271128512749486490357549593741376367473050679480963617001 : Int) * 1) * (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 : Int) = (7145239473612606437926423228504063600771902824240469023521536843828589645675391115681591004091329254024425019538336663876 : Int) * 1 * 7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH1)) = N3.frac (7145239473612606437926423228504063600771902824240469023521536843828589645675391115681591004091329254024425019538336663876) (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7145239473612606437926423228504063600771902824240469023521536843828589645675391115681591004091329254024425019538336663876 : Int) * 7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 = (7145239473612606437926423228504063600771902824240469023521536843828589645675391115681591004091329254024425019538336663876 : Int) * 7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F04LogY ^ 2) * q11EdgeS003G006082F04LogH1)) = q11EdgeS003G006082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 0 5 q11EdgeS003G006082F04LogH1 q11EdgeS003G006082F04LogH0 q11EdgeS003G006082F04LogH1_exact hBridge32
theorem q11EdgeS003G006082F04LogP0_exact : (q11EdgeS003G006082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F04LogP0 := by
  have hBridge1 : q11EdgeS003G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082F04LogP1_exact : (q11EdgeS003G006082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F04LogP1 := by
  have hBridge1 : q11EdgeS003G006082F04LogP1 = N3.frac (20292842095024420196401) (915961318542489222680625) := rfl
  have hBridge2 : q11EdgeS003G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt4 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge8 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge10 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20292842095024420196401 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 1 * 915961318542489222680625 := rfl
  have hBridge15 : (q11EdgeS003G006082F04LogP0 * (q11EdgeS003G006082F04LogY ^ 2)) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20292842095024420196401 : Int) * 915961318542489222680625 = (20292842095024420196401 : Int) * 915961318542489222680625 := rfl
  have hBridge19 : (q11EdgeS003G006082F04LogP0 * (q11EdgeS003G006082F04LogY ^ 2)) = q11EdgeS003G006082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 0 q11EdgeS003G006082F04LogP0 q11EdgeS003G006082F04LogP1 q11EdgeS003G006082F04LogP0_exact hBridge19
theorem q11EdgeS003G006082F04LogP2_exact : (q11EdgeS003G006082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F04LogP2 := by
  have hBridge1 : q11EdgeS003G006082F04LogP2 = N3.frac (411799440293595099403989356946182263413352801) (838985137066095411108976092852128737910750390625) := rfl
  have hBridge2 : q11EdgeS003G006082F04LogP1 = N3.frac (20292842095024420196401) (915961318542489222680625) := rfl
  have hBridge3 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt4 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge8 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge10 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge9.trans hBridge8
  have hInt11 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (838985137066095411108976092852128737910750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20292842095024420196401 : Int) * (20292842095024420196401 : Int) * (838985137066095411108976092852128737910750390625 : Int) = (411799440293595099403989356946182263413352801 : Int) * 915961318542489222680625 * 915961318542489222680625 := rfl
  have hBridge15 : (q11EdgeS003G006082F04LogP1 * (q11EdgeS003G006082F04LogY ^ 2)) = N3.frac (411799440293595099403989356946182263413352801) (838985137066095411108976092852128737910750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (838985137066095411108976092852128737910750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (838985137066095411108976092852128737910750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (411799440293595099403989356946182263413352801 : Int) * 838985137066095411108976092852128737910750390625 = (411799440293595099403989356946182263413352801 : Int) * 838985137066095411108976092852128737910750390625 := rfl
  have hBridge19 : (q11EdgeS003G006082F04LogP1 * (q11EdgeS003G006082F04LogY ^ 2)) = q11EdgeS003G006082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 1 q11EdgeS003G006082F04LogP1 q11EdgeS003G006082F04LogP2 q11EdgeS003G006082F04LogP1_exact hBridge19
theorem q11EdgeS003G006082F04LogP3_exact : (q11EdgeS003G006082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F04LogP3 := by
  have hBridge1 : q11EdgeS003G006082F04LogP3 = N3.frac (8356581016697362015280776098999284622676403569678654887046323469201) (768477932384611800720713304705216004896405427436414850836856828369140625) := rfl
  have hBridge2 : q11EdgeS003G006082F04LogP2 = N3.frac (411799440293595099403989356946182263413352801) (838985137066095411108976092852128737910750390625) := rfl
  have hBridge3 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt4 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge8 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge10 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge9.trans hBridge8
  have hInt11 : (838985137066095411108976092852128737910750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (768477932384611800720713304705216004896405427436414850836856828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (411799440293595099403989356946182263413352801 : Int) * (20292842095024420196401 : Int) * (768477932384611800720713304705216004896405427436414850836856828369140625 : Int) = (8356581016697362015280776098999284622676403569678654887046323469201 : Int) * 838985137066095411108976092852128737910750390625 * 915961318542489222680625 := rfl
  have hBridge15 : (q11EdgeS003G006082F04LogP2 * (q11EdgeS003G006082F04LogY ^ 2)) = N3.frac (8356581016697362015280776098999284622676403569678654887046323469201) (768477932384611800720713304705216004896405427436414850836856828369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (768477932384611800720713304705216004896405427436414850836856828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (768477932384611800720713304705216004896405427436414850836856828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8356581016697362015280776098999284622676403569678654887046323469201 : Int) * 768477932384611800720713304705216004896405427436414850836856828369140625 = (8356581016697362015280776098999284622676403569678654887046323469201 : Int) * 768477932384611800720713304705216004896405427436414850836856828369140625 := rfl
  have hBridge19 : (q11EdgeS003G006082F04LogP2 * (q11EdgeS003G006082F04LogY ^ 2)) = q11EdgeS003G006082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 2 q11EdgeS003G006082F04LogP2 q11EdgeS003G006082F04LogP3 q11EdgeS003G006082F04LogP2_exact hBridge19
theorem q11EdgeS003G006082F04LogP4_exact : (q11EdgeS003G006082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F04LogP4 := by
  have hBridge1 : q11EdgeS003G006082F04LogP4 = N3.frac (169578779026118195128812384306834324081431183072027530468270993351587658505997864094545601) (703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625) := rfl
  have hBridge2 : q11EdgeS003G006082F04LogP3 = N3.frac (8356581016697362015280776098999284622676403569678654887046323469201) (768477932384611800720713304705216004896405427436414850836856828369140625) := rfl
  have hBridge3 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt4 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge8 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge10 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge9.trans hBridge8
  have hInt11 : (768477932384611800720713304705216004896405427436414850836856828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8356581016697362015280776098999284622676403569678654887046323469201 : Int) * (20292842095024420196401 : Int) * (703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625 : Int) = (169578779026118195128812384306834324081431183072027530468270993351587658505997864094545601 : Int) * 768477932384611800720713304705216004896405427436414850836856828369140625 * 915961318542489222680625 := rfl
  have hBridge15 : (q11EdgeS003G006082F04LogP3 * (q11EdgeS003G006082F04LogY ^ 2)) = N3.frac (169578779026118195128812384306834324081431183072027530468270993351587658505997864094545601) (703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169578779026118195128812384306834324081431183072027530468270993351587658505997864094545601 : Int) * 703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625 = (169578779026118195128812384306834324081431183072027530468270993351587658505997864094545601 : Int) * 703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625 := rfl
  have hBridge19 : (q11EdgeS003G006082F04LogP3 * (q11EdgeS003G006082F04LogY ^ 2)) = q11EdgeS003G006082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 3 q11EdgeS003G006082F04LogP3 q11EdgeS003G006082F04LogP4 q11EdgeS003G006082F04LogP3_exact hBridge19
theorem q11EdgeS003G006082F04LogP5_exact : (q11EdgeS003G006082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F04LogP5 := by
  have hBridge1 : q11EdgeS003G006082F04LogP5 = N3.frac (3441235385444055561644647485452730207829192904130328320693209374575877360769535402343768217947549404609270582001) (644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625) := rfl
  have hBridge2 : q11EdgeS003G006082F04LogP4 = N3.frac (169578779026118195128812384306834324081431183072027530468270993351587658505997864094545601) (703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625) := rfl
  have hBridge3 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt4 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge8 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge10 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge9.trans hBridge8
  have hInt11 : (703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169578779026118195128812384306834324081431183072027530468270993351587658505997864094545601 : Int) * (20292842095024420196401 : Int) * (644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625 : Int) = (3441235385444055561644647485452730207829192904130328320693209374575877360769535402343768217947549404609270582001 : Int) * 703896060217814904093039861752200460139723031630198722226474874438940205000542055273590087890625 * 915961318542489222680625 := rfl
  have hBridge15 : (q11EdgeS003G006082F04LogP4 * (q11EdgeS003G006082F04LogY ^ 2)) = N3.frac (3441235385444055561644647485452730207829192904130328320693209374575877360769535402343768217947549404609270582001) (644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3441235385444055561644647485452730207829192904130328320693209374575877360769535402343768217947549404609270582001 : Int) * 644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625 = (3441235385444055561644647485452730207829192904130328320693209374575877360769535402343768217947549404609270582001 : Int) * 644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625 := rfl
  have hBridge19 : (q11EdgeS003G006082F04LogP4 * (q11EdgeS003G006082F04LogY ^ 2)) = q11EdgeS003G006082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 4 q11EdgeS003G006082F04LogP4 q11EdgeS003G006082F04LogP5 q11EdgeS003G006082F04LogP4_exact hBridge19
theorem q11EdgeS003G006082F04LogP6_exact : (q11EdgeS003G006082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F04LogP6 := by
  have hBridge1 : q11EdgeS003G006082F04LogP6 = N3.frac (69832446288626716612835984697644382348279510796888080350913996958733927563575686907501262941111922435547894023252251134372815995578401) (590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625) := rfl
  have hBridge2 : q11EdgeS003G006082F04LogP5 = N3.frac (3441235385444055561644647485452730207829192904130328320693209374575877360769535402343768217947549404609270582001) (644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625) := rfl
  have hBridge3 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hInt4 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge8 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge10 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge9.trans hBridge8
  have hInt11 : (644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3441235385444055561644647485452730207829192904130328320693209374575877360769535402343768217947549404609270582001 : Int) * (20292842095024420196401 : Int) * (590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625 : Int) = (69832446288626716612835984697644382348279510796888080350913996958733927563575686907501262941111922435547894023252251134372815995578401 : Int) * 644741563433973133188621200244271402185051212521284307119624705414314648447809511393094673668177535141034030914306640625 * 915961318542489222680625 := rfl
  have hBridge15 : (q11EdgeS003G006082F04LogP5 * (q11EdgeS003G006082F04LogY ^ 2)) = N3.frac (69832446288626716612835984697644382348279510796888080350913996958733927563575686907501262941111922435547894023252251134372815995578401) (590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69832446288626716612835984697644382348279510796888080350913996958733927563575686907501262941111922435547894023252251134372815995578401 : Int) * 590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625 = (69832446288626716612835984697644382348279510796888080350913996958733927563575686907501262941111922435547894023252251134372815995578401 : Int) * 590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625 := rfl
  have hBridge19 : (q11EdgeS003G006082F04LogP5 * (q11EdgeS003G006082F04LogY ^ 2)) = q11EdgeS003G006082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04LogY ^ 2) 5 q11EdgeS003G006082F04LogP5 q11EdgeS003G006082F04LogP6 q11EdgeS003G006082F04LogP5_exact hBridge19
def q11EdgeS003G006082F04LogPositive : QI := ⟨((4242977913367 : Rat) / 1099511627776), ((4242977913449 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082F04LogPositive_exact : logPos q11EdgeS003G006082F04LogArgument q11EdgeS003G006082F04LogK = q11EdgeS003G006082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082F04LogArgument q11EdgeS003G006082F04LogK q11EdgeS003G006082F04LogDown q11EdgeS003G006082F04LogUp q11EdgeS003G006082F04LogY q11EdgeS003G006082F04LogH0 q11EdgeS003G006082F04LogP6 q11EdgeS003G006082F04LogPositive
    q11EdgeS003G006082F04LogDown_exact q11EdgeS003G006082F04LogUp_exact q11EdgeS003G006082F04LogY_exact q11EdgeS003G006082F04LogH0_exact q11EdgeS003G006082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F04LogDown = N3.frac (407302866937) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082F04LogUp = N3.frac (814605733875) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082F04LogY = N3.frac (-142452946951) (957058680825) := rfl
  have hBridge7 : q11EdgeS003G006082F04LogH0 = N3.frac (7145239473612606437926423228504063600771902824240469023521536843828589645675391115681591004091329254024425019538336663876) (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875) := rfl
  have hBridge8 : q11EdgeS003G006082F04LogP6 = N3.frac (69832446288626716612835984697644382348279510796888080350913996958733927563575686907501262941111922435547894023252251134372815995578401) (590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (407302866937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407302866936 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957058680825 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957058680824 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142452946951 : Int) * 1 < (0 : Int) * 957058680825 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142452946950 rfl
  have hBridge16 : q11EdgeS003G006082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082F04LogY) = N3.frac (142452946951) (957058680825) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142452946951) (957058680825))
  have hInt18 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142452946951 : Int) * (7145239473612606437926423228504063600771902824240469023521536843828589645675391115681591004091329254024425019538336663876 : Int) * (6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 : Int) = (-1017860419686727789226773842611263523208689915672854610675072259219906052532544377168366387513100950182615820566571811289906146042076 : Int) * 957058680825 * 7092157197773704465074833202686985424035563337734127378315871759557461132925904625324041410349952886551374340057373046875 := rfl
  have hBridge22 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0) = N3.frac (-1017860419686727789226773842611263523208689915672854610675072259219906052532544377168366387513100950182615820566571811289906146042076) (6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1017860419686727789226773842611263523208689915672854610675072259219906052532544377168366387513100950182615820566571811289906146042076 : Int) * (6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 : Int) = (-2035720839373455578453547685222527046417379831345709221350144518439812105065088754336732775026201900365231641133143622579812292084152 : Int) * 1 * 6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) = N3.frac (-2035720839373455578453547685222527046417379831345709221350144518439812105065088754336732775026201900365231641133143622579812292084152) (6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (565198978712121853238180252113708151523732548459474492905323964104131267425267995164653555575752818210272361516851726264731979923305382300913333892822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142452946951 : Int) * (69832446288626716612835984697644382348279510796888080350913996958733927563575686907501262941111922435547894023252251134372815995578401 : Int) * (565198978712121853238180252113708151523732548459474492905323964104131267425267995164653555575752818210272361516851726264731979923305382300913333892822265625 : Int) = (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351 : Int) * 957058680825 * 590558332562127986629225977183130213444853895862968432425036892569090780364447560690828610431514204128291426301061602164619789183139801025390625 := rfl
  have hBridge32 : ((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) = N3.frac (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351) (565198978712121853238180252113708151523732548459474492905323964104131267425267995164653555575752818210272361516851726264731979923305382300913333892822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957058680825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142452946951 : Int) * (-142452946951 : Int) * (915961318542489222680625 : Int) = (20292842095024420196401 : Int) * 957058680825 * 957058680825 := rfl
  have hBridge37 : (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) = N3.frac (20292842095024420196401) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082F04LogY ^ 2) = (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogY) := pow_two q11EdgeS003G006082F04LogY
  have hBridge39 : (q11EdgeS003G006082F04LogY ^ 2) = N3.frac (20292842095024420196401) (915961318542489222680625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 915961318542489222680625 - (20292842095024420196401 : Int) * 1) * (915961318542489222680625 : Int) = (895668476447464802484224 : Int) * 1 * 915961318542489222680625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2)) = N3.frac (895668476447464802484224) (915961318542489222680625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (565198978712121853238180252113708151523732548459474492905323964104131267425267995164653555575752818210272361516851726264731979923305382300913333892822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (915961318542489222680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (552677168680313053088044935246663298741792902147976785854482455661814568394471897965139485988728315649221488526046776992644407644651520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (895668476447464802484224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351 : Int) * 915961318542489222680625 * (552677168680313053088044935246663298741792902147976785854482455661814568394471897965139485988728315649221488526046776992644407644651520000000000000000000000 : Int) = (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351 : Int) * 565198978712121853238180252113708151523732548459474492905323964104131267425267995164653555575752818210272361516851726264731979923305382300913333892822265625 * (895668476447464802484224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))) = N3.frac (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351) (552677168680313053088044935246663298741792902147976785854482455661814568394471897965139485988728315649221488526046776992644407644651520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (552677168680313053088044935246663298741792902147976785854482455661814568394471897965139485988728315649221488526046776992644407644651520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (276338584340156526544022467623331649370896451073988392927241227830907284197235948982569742994364157824610744263023388496322203822325760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351 : Int) * (276338584340156526544022467623331649370896451073988392927241227830907284197235948982569742994364157824610744263023388496322203822325760000000000000000000000 : Int) = (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351 : Int) * 1 * 552677168680313053088044935246663298741792902147976785854482455661814568394471897965139485988728315649221488526046776992644407644651520000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2)))) = N3.frac (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351) (276338584340156526544022467623331649370896451073988392927241227830907284197235948982569742994364157824610744263023388496322203822325760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G006082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G006082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G006082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G006082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((814605733875 : Int) * 549755813888 - (407302866937 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G006082F04LogUp - q11EdgeS003G006082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814605733874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (407302866937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (814605733874 : Int) = (1 : Int) * 1099511627776 * (407302866937 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082F04LogUp - q11EdgeS003G006082F04LogDown) / q11EdgeS003G006082F04LogDown) = N3.frac (1) (814605733874) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (276338584340156526544022467623331649370896451073988392927241227830907284197235948982569742994364157824610744263023388496322203822325760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2035720839373455578453547685222527046417379831345709221350144518439812105065088754336732775026201900365231641133143622579812292084152 : Int) * 276338584340156526544022467623331649370896451073988392927241227830907284197235948982569742994364157824610744263023388496322203822325760000000000000000000000 - (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351 : Int) * 6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875) * (607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000 : Int) = (-182333098289282960697592005112824482426372534396163670261086635275978719309287796663410687691368800403413675313456543351752146053776814681988178192077733577 : Int) * 6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 * 276338584340156526544022467623331649370896451073988392927241227830907284197235948982569742994364157824610744263023388496322203822325760000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))))) = N3.frac (-182333098289282960697592005112824482426372534396163670261086635275978719309287796663410687691368800403413675313456543351752146053776814681988178192077733577) (607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-182333098289282960697592005112824482426372534396163670261086635275978719309287796663410687691368800403413675313456543351752146053776814681988178192077733577 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000) * (607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000 : Int) = (2346038601832758235733623010359464671955209260375105752079252385254089932998199436792282634640340850800127999881919504327839190023131769417539480448082067767 : Int) * 607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))))) + ((q11EdgeS003G006082F04LogK : Rat) * L2.lo)) = N3.frac (2346038601832758235733623010359464671955209260375105752079252385254089932998199436792282634640340850800127999881919504327839190023131769417539480448082067767) (607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (276338584340156526544022467623331649370896451073988392927241227830907284197235948982569742994364157824610744263023388496322203822325760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2035720839373455578453547685222527046417379831345709221350144518439812105065088754336732775026201900365231641133143622579812292084152 : Int) * 276338584340156526544022467623331649370896451073988392927241227830907284197235948982569742994364157824610744263023388496322203822325760000000000000000000000 + (9947837766612298496289634933797382973322621957669329446112977073125899519337924006907662653715718923664730863914122891336140329674614208214405351 : Int) * 6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875) * (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 : Int) = (-303888497075854124207496486215250147862773415522573556078902642855136033645889731297206370101625141211774186748886212584216675553162995385699792793223916721 : Int) * 6787610611904830222217932149870516115323479495897557893273503936361935337664276253182392960347198411203759209486064403057098388671875 * 276338584340156526544022467623331649370896451073988392927241227830907284197235948982569742994364157824610744263023388496322203822325760000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))))) = N3.frac (-303888497075854124207496486215250147862773415522573556078902642855136033645889731297206370101625141211774186748886212584216675553162995385699792793223916721) (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814605733874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-303888497075854124207496486215250147862773415522573556078902642855136033645889731297206370101625141211774186748886212584216675553162995385699792793223916721 : Int) * 814605733874 + (1 : Int) * 1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000) * (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 : Int) = (-303888497074610281408728964334978854799586606462308796232681562222906642380182988790772886004134888681098481491015564870211279944464115385699792793223916721 : Int) * 1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 * 814605733874 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))))) + ((q11EdgeS003G006082F04LogUp - q11EdgeS003G006082F04LogDown) / q11EdgeS003G006082F04LogDown)) = N3.frac (-303888497074610281408728964334978854799586606462308796232681562222906642380182988790772886004134888681098481491015564870211279944464115385699792793223916721) (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-303888497074610281408728964334978854799586606462308796232681562222906642380182988790772886004134888681098481491015564870211279944464115385699792793223916721 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000) * (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 : Int) = (3910064336462125045982708843640986512753684879110853537287376527250835522776695040647662611467720387535754178180487192734582383224170039327098726757800252239 : Int) * 1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))))) + ((q11EdgeS003G006082F04LogUp - q11EdgeS003G006082F04LogDown) / q11EdgeS003G006082F04LogDown)) + ((q11EdgeS003G006082F04LogK : Rat) * L2.hi)) = N3.frac (3910064336462125045982708843640986512753684879110853537287376527250835522776695040647662611467720387535754178180487192734582383224170039327098726757800252239) (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4242977913367 : Int) * 607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000 ≤ (2346038601832758235733623010359464671955209260375105752079252385254089932998199436792282634640340850800127999881919504327839190023131769417539480448082067767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413365299115171059202230130297245518240411200631377657411401922361149761916667083750311401994933544634395093850997094021216383406574928216040187730111496192 rfl
  have hInt115 : (2346038601832758235733623010359464671955209260375105752079252385254089932998199436792282634640340850800127999881919504327839190023131769417539480448082067767 : Int) * 1099511627776 < ((4242977913367 : Int)+1) * 607944885548344358396849428771329628615972192362774464439930701227996025233919087761653434587601147214143637378651454691908848409116672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194579586433173299194619298474084110375560991731396807028528778866846263317252004011342032592667602579748543527654360670692465002541743783959812269888503807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))))) + ((q11EdgeS003G006082F04LogK : Rat) * L2.lo))) = N3.frac (4242977913367) 1099511627776 := root129_rdn_cert (4242977913367 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4242977913449 : Int)-1) * 1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 < (3910064336462125045982708843640986512753684879110853537287376527250835522776695040647662611467720387535754178180487192734582383224170039327098726757800252239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194266411096237512893603938901770844340888668982809257383410455161942322391532169523837815594870252627799323112458054509983008231915004926002244366278590463 rfl
  have hInt119 : (3910064336462125045982708843640986512753684879110853537287376527250835522776695040647662611467720387535754178180487192734582383224170039327098726757800252239 : Int) * 1099511627776 ≤ (4242977913449 : Int) * 1013241475913907263994749047952216047693286987271290774066551168713326708723198479602755724312668578690239395631085757819848080681861120000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818975064817669751101145109050445203352398318288481516683140713551384386331666310078917908717798326062440072518627703309865072449946115073997755633721409536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))))) + ((q11EdgeS003G006082F04LogUp - q11EdgeS003G006082F04LogDown) / q11EdgeS003G006082F04LogDown)) + ((q11EdgeS003G006082F04LogK : Rat) * L2.hi))) = N3.frac (4242977913449) 1099511627776 := root129_rup_cert (4242977913449 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082F04LogPositive.lo = N3.frac (4242977913367) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G006082F04LogPositive.hi = N3.frac (4242977913449) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4242977913367 : Int) * 1099511627776 = (4242977913367 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))))) + ((q11EdgeS003G006082F04LogK : Rat) * L2.lo))) = q11EdgeS003G006082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4242977913449 : Int) * 1099511627776 = (4242977913449 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082F04LogY * q11EdgeS003G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082F04LogY) * q11EdgeS003G006082F04LogP6) / ((1 : Rat) - (q11EdgeS003G006082F04LogY ^ 2))))) + ((q11EdgeS003G006082F04LogUp - q11EdgeS003G006082F04LogDown) / q11EdgeS003G006082F04LogDown)) + ((q11EdgeS003G006082F04LogK : Rat) * L2.hi))) = q11EdgeS003G006082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082F04LogValue : QI := ⟨((4242977913367 : Rat) / 1099511627776), ((4242977913449 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082F04LogValue_exact : logI q11EdgeS003G006082F04LogArgument = q11EdgeS003G006082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082F04LogArgument q11EdgeS003G006082F04LogK q11EdgeS003G006082F04LogPositive q11EdgeS003G006082F04LogValue q11EdgeS003G006082F04LogK_exact q11EdgeS003G006082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F04LogArgument = N3.frac (1207972718745582703750471321282329752697666041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (1207972718745582703750471321282329752697666041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1207972718745582703750471321282329752697666040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F04LogPositive.lo = N3.frac (4242977913367) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G006082F04LogPositive.hi = N3.frac (4242977913449) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G006082F04LogValue.lo = N3.frac (4242977913367) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G006082F04LogValue.hi = N3.frac (4242977913449) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4242977913367 : Int) * 1099511627776 = (4242977913367 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G006082F04LogPositive.lo = q11EdgeS003G006082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4242977913449 : Int) * 1099511627776 = (4242977913449 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G006082F04LogPositive.hi = q11EdgeS003G006082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082F04AtanMagnitude : Rat := ((34738030610510070229429 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082F04AtanReduced : Rat := ((1114427229050000000000 : Rat) / 34738030610510070229429)
def q11EdgeS003G006082F04AtanRatio : Rat := ((1114427229050000000000 : Rat) / 34738030610510070229429)
def q11EdgeS003G006082F04AtanDown : Rat := ((17636660385 : Rat) / 549755813888)
def q11EdgeS003G006082F04AtanUp : Rat := ((35273320771 : Rat) / 1099511627776)
def q11EdgeS003G006082F04AtanIndex : Nat := 0
theorem q11EdgeS003G006082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082F04AtanArgument = q11EdgeS003G006082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082F04AtanArgument = N3.frac (34738030610510070229429) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (34738030610510070229429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34738030610510070229429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082F04AtanMagnitude = N3.frac (34738030610510070229429) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34738030610510070229429 : Int) * 1114427229050000000000 = (34738030610510070229429 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082F04AtanArgument = q11EdgeS003G006082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082F04AtanMagnitude = q11EdgeS003G006082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G006082F04AtanMagnitude = N3.frac (34738030610510070229429) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (34738030610510070229429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33623603381460070229428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (34738030610510070229429 : Int) = (1114427229050000000000 : Int) * 1 * (34738030610510070229429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082F04AtanMagnitude) = N3.frac (1114427229050000000000) (34738030610510070229429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082F04AtanReduced = N3.frac (1114427229050000000000) (34738030610510070229429) := rfl
  have hInt14 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 34738030610510070229429 = (1114427229050000000000 : Int) * 34738030610510070229429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082F04AtanMagnitude) = q11EdgeS003G006082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082F04AtanIndex_exact : atIdx q11EdgeS003G006082F04AtanReduced = q11EdgeS003G006082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G006082F04AtanReduced = N3.frac (1114427229050000000000) (34738030610510070229429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34738030610510070229429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34738030610510070229428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1114427229050000000000 : Int) * 8 < (1 : Int) * 34738030610510070229429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25822612778110070229428 rfl
  have hBridge13 : q11EdgeS003G006082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G006082F04AtanIndex]
theorem q11EdgeS003G006082F04AtanRatio_exact : (q11EdgeS003G006082F04AtanReduced - (q11EdgeS003G006082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082F04AtanReduced * ((q11EdgeS003G006082F04AtanIndex : Rat) / 4)) = q11EdgeS003G006082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G006082F04AtanReduced = N3.frac (1114427229050000000000) (34738030610510070229429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G006082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G006082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G006082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 1 - (0 : Int) * 34738030610510070229429) * (34738030610510070229429 : Int) = (1114427229050000000000 : Int) * 34738030610510070229429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G006082F04AtanReduced - ((q11EdgeS003G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114427229050000000000) (34738030610510070229429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34738030610510070229429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G006082F04AtanReduced * ((q11EdgeS003G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082F04AtanReduced * ((q11EdgeS003G006082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1114427229050000000000 : Int) * 1 * (34738030610510070229429 : Int) = (1114427229050000000000 : Int) * 34738030610510070229429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F04AtanReduced - ((q11EdgeS003G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F04AtanReduced * ((q11EdgeS003G006082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1114427229050000000000) (34738030610510070229429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082F04AtanRatio = N3.frac (1114427229050000000000) (34738030610510070229429) := rfl
  have hInt35 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34738030610510070229429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1114427229050000000000 : Int) * 34738030610510070229429 = (1114427229050000000000 : Int) * 34738030610510070229429 := rfl
  have hBridge38 : ((q11EdgeS003G006082F04AtanReduced - ((q11EdgeS003G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F04AtanReduced * ((q11EdgeS003G006082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082F04AtanDown_exact : rdn q11EdgeS003G006082F04AtanRatio = q11EdgeS003G006082F04AtanDown := by
  have hBridge1 : q11EdgeS003G006082F04AtanRatio = N3.frac (1114427229050000000000) (34738030610510070229429) := rfl
  have hInt2 : 0 < (34738030610510070229429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35273320770 : Int) * 34738030610510070229429 ≤ (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8062053574923389059670 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 < ((35273320770 : Int)+1) * 34738030610510070229429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26675977035586681169758 rfl
  have hBridge5 : (rdn q11EdgeS003G006082F04AtanRatio) = N3.frac (35273320770) 1099511627776 := root129_rdn_cert (35273320770 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35273320770 : Int) * 549755813888 = (17636660385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082F04AtanRatio) = q11EdgeS003G006082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082F04AtanUp_exact : rup q11EdgeS003G006082F04AtanRatio = q11EdgeS003G006082F04AtanUp := by
  have hBridge1 : q11EdgeS003G006082F04AtanRatio = N3.frac (1114427229050000000000) (34738030610510070229429) := rfl
  have hInt2 : 0 < (34738030610510070229429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35273320771 : Int)-1) * 34738030610510070229429 < (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8062053574923389059669 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 ≤ (35273320771 : Int) * 34738030610510070229429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26675977035586681169759 rfl
  have hBridge5 : (rup q11EdgeS003G006082F04AtanRatio) = N3.frac (35273320771) 1099511627776 := root129_rup_cert (35273320771 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F04AtanUp = N3.frac (35273320771) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35273320771 : Int) * 1099511627776 = (35273320771 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082F04AtanRatio) = q11EdgeS003G006082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082F04AtanH0 : Rat := ((194106514359509395092413342620743601601725009858318055677853060352476571314404313345194167997356583249417302659647164473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS003G006082F04AtanH1 : Rat := ((642068413320577107294147597676121974182529178950151612144122575647782807802907612524368708188437 : Rat) / (231 * 2 ^ 312))
def q11EdgeS003G006082F04AtanH2 : Rat := ((2124176427879946267385018503868400270328302420627127774979035878054363293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G006082F04AtanH3 : Rat := ((1003978748283346329287923898379342233648824494471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G006082F04AtanH4 : Rat := ((3321746537834407775307959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G006082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F04AtanP1 : Rat := ((311051789535828348225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G006082F04AtanP2 : Rat := ((96753215773441253911714467811531860650625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G006082F04AtanP3 : Rat := ((30095260909675036508982076177546683351163657717510267563890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G006082F04AtanP4 : Rat := ((9361184762502081457390775098084613741741932137696355698039651034815433248312890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G006082F04AtanP5 : Rat := ((2911813272551800722265657091793969316901952910271762010217458777597694881238371425848820576568837890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G006082F04AtanP6 : Rat := ((905724729221414306003287883424020394573680171425693051648026705600642624942538449238250587483360105637165123066386962890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G006082F04AtanH6_exact : hsum (-q11EdgeS003G006082F04AtanDown ^ 2) 6 0 = q11EdgeS003G006082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge8 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (-311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082F04AtanH5_exact : hsum (-q11EdgeS003G006082F04AtanDown ^ 2) 5 1 = q11EdgeS003G006082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge8 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (-311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-311051789535828348225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH6)) = q11EdgeS003G006082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F04AtanDown ^ 2) 5 0 q11EdgeS003G006082F04AtanH6 q11EdgeS003G006082F04AtanH5 q11EdgeS003G006082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bf043dcafbcfc7d2 : q11EdgeS003G006082F04AtanH4 = N3.frac (3321746537834407775307959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanH4_exact : hsum (-q11EdgeS003G006082F04AtanDown ^ 2) 4 2 = q11EdgeS003G006082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge8 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (-311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F04AtanH4 = N3.frac (3321746537834407775307959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf043dcafbcfc7d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-311051789535828348225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-311051789535828348225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH5) = N3.frac (-311051789535828348225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-311051789535828348225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321746537834407775307959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH5)) = N3.frac (3321746537834407775307959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321746537834407775307959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321746537834407775307959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH5)) = q11EdgeS003G006082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F04AtanDown ^ 2) 4 1 q11EdgeS003G006082F04AtanH5 q11EdgeS003G006082F04AtanH4 q11EdgeS003G006082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8251ee14e4c050b : q11EdgeS003G006082F04AtanH3 = N3.frac (1003978748283346329287923898379342233648824494471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanH3_exact : hsum (-q11EdgeS003G006082F04AtanDown ^ 2) 3 3 = q11EdgeS003G006082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge8 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (-311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F04AtanH3 = N3.frac (1003978748283346329287923898379342233648824494471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d8251ee14e4c050b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F04AtanH4 = N3.frac (3321746537834407775307959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf043dcafbcfc7d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-311051789535828348225 : Int) * (3321746537834407775307959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-114803911664203853872774873300334623518446975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH4) = N3.frac (-114803911664203853872774873300334623518446975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-114803911664203853872774873300334623518446975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003978748283346329287923898379342233648824494471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH4)) = N3.frac (1003978748283346329287923898379342233648824494471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003978748283346329287923898379342233648824494471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003978748283346329287923898379342233648824494471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH4)) = q11EdgeS003G006082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F04AtanDown ^ 2) 3 2 q11EdgeS003G006082F04AtanH4 q11EdgeS003G006082F04AtanH3 q11EdgeS003G006082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bdd5291ab4abd0c0 : q11EdgeS003G006082F04AtanH2 = N3.frac (2124176427879946267385018503868400270328302420627127774979035878054363293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanH2_exact : hsum (-q11EdgeS003G006082F04AtanDown ^ 2) 2 4 = q11EdgeS003G006082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge8 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (-311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F04AtanH2 = N3.frac (2124176427879946267385018503868400270328302420627127774979035878054363293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bdd5291ab4abd0c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F04AtanH3 = N3.frac (1003978748283346329287923898379342233648824494471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d8251ee14e4c050b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-311051789535828348225 : Int) * (1003978748283346329287923898379342233648824494471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-312289386309475828977260342584713805327828560270256802204316575163975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH3) = N3.frac (-312289386309475828977260342584713805327828560270256802204316575163975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-312289386309475828977260342584713805327828560270256802204316575163975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124176427879946267385018503868400270328302420627127774979035878054363293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH3)) = N3.frac (2124176427879946267385018503868400270328302420627127774979035878054363293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124176427879946267385018503868400270328302420627127774979035878054363293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124176427879946267385018503868400270328302420627127774979035878054363293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH3)) = q11EdgeS003G006082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F04AtanDown ^ 2) 2 3 q11EdgeS003G006082F04AtanH3 q11EdgeS003G006082F04AtanH2 q11EdgeS003G006082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b80bd647923f3f0d : q11EdgeS003G006082F04AtanH1 = N3.frac (642068413320577107294147597676121974182529178950151612144122575647782807802907612524368708188437) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanH1_exact : hsum (-q11EdgeS003G006082F04AtanDown ^ 2) 1 5 = q11EdgeS003G006082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge8 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (-311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F04AtanH1 = N3.frac (642068413320577107294147597676121974182529178950151612144122575647782807802907612524368708188437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b80bd647923f3f0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F04AtanH2 = N3.frac (2124176427879946267385018503868400270328302420627127774979035878054363293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bdd5291ab4abd0c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-311051789535828348225 : Int) * (2124176427879946267385018503868400270328302420627127774979035878054363293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-132145775836376142076674960896207595938513554978451272170344318331406364016892637408452340985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH2) = N3.frac (-132145775836376142076674960896207595938513554978451272170344318331406364016892637408452340985) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-132145775836376142076674960896207595938513554978451272170344318331406364016892637408452340985 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642068413320577107294147597676121974182529178950151612144122575647782807802907612524368708188437 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH2)) = N3.frac (642068413320577107294147597676121974182529178950151612144122575647782807802907612524368708188437) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642068413320577107294147597676121974182529178950151612144122575647782807802907612524368708188437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642068413320577107294147597676121974182529178950151612144122575647782807802907612524368708188437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH2)) = q11EdgeS003G006082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F04AtanDown ^ 2) 1 4 q11EdgeS003G006082F04AtanH2 q11EdgeS003G006082F04AtanH1 q11EdgeS003G006082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b1a455f05e61389d : q11EdgeS003G006082F04AtanH0 = N3.frac (194106514359509395092413342620743601601725009858318055677853060352476571314404313345194167997356583249417302659647164473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanH0_exact : hsum (-q11EdgeS003G006082F04AtanDown ^ 2) 0 6 = q11EdgeS003G006082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge8 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (-311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F04AtanH0 = N3.frac (194106514359509395092413342620743601601725009858318055677853060352476571314404313345194167997356583249417302659647164473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b1a455f05e61389d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F04AtanH1 = N3.frac (642068413320577107294147597676121974182529178950151612144122575647782807802907612524368708188437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b80bd647923f3f0d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-311051789535828348225 : Int) * (642068413320577107294147597676121974182529178950151612144122575647782807802907612524368708188437 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-66572176322598465697766992764127229707945266535665501796129543646345575533940547855336106716281028477760076584824775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH1) = N3.frac (-66572176322598465697766992764127229707945266535665501796129543646345575533940547855336106716281028477760076584824775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-66572176322598465697766992764127229707945266535665501796129543646345575533940547855336106716281028477760076584824775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194106514359509395092413342620743601601725009858318055677853060352476571314404313345194167997356583249417302659647164473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH1)) = N3.frac (194106514359509395092413342620743601601725009858318055677853060352476571314404313345194167997356583249417302659647164473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194106514359509395092413342620743601601725009858318055677853060352476571314404313345194167997356583249417302659647164473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194106514359509395092413342620743601601725009858318055677853060352476571314404313345194167997356583249417302659647164473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F04AtanDown ^ 2)) * q11EdgeS003G006082F04AtanH1)) = q11EdgeS003G006082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F04AtanDown ^ 2) 0 5 q11EdgeS003G006082F04AtanH1 q11EdgeS003G006082F04AtanH0 q11EdgeS003G006082F04AtanH1_exact hBridge33
theorem q11EdgeS003G006082F04AtanP0_exact : (q11EdgeS003G006082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_af28ea3e166495c4 : q11EdgeS003G006082F04AtanP1 = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanP1_exact : (q11EdgeS003G006082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G006082F04AtanP1 = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_af28ea3e166495c4
  have hBridge2 : q11EdgeS003G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge10 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (311051789535828348225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F04AtanP0 * (q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311051789535828348225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (311051789535828348225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F04AtanP0 * (q11EdgeS003G006082F04AtanDown ^ 2)) = q11EdgeS003G006082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04AtanDown ^ 2) 0 q11EdgeS003G006082F04AtanP0 q11EdgeS003G006082F04AtanP1 q11EdgeS003G006082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_25476c6b89106fdf : q11EdgeS003G006082F04AtanP2 = N3.frac (96753215773441253911714467811531860650625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanP2_exact : (q11EdgeS003G006082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G006082F04AtanP2 = N3.frac (96753215773441253911714467811531860650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_25476c6b89106fdf
  have hBridge2 : q11EdgeS003G006082F04AtanP1 = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_af28ea3e166495c4
  have hBridge3 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge10 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311051789535828348225 : Int) * (311051789535828348225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (96753215773441253911714467811531860650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F04AtanP1 * (q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (96753215773441253911714467811531860650625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96753215773441253911714467811531860650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (96753215773441253911714467811531860650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F04AtanP1 * (q11EdgeS003G006082F04AtanDown ^ 2)) = q11EdgeS003G006082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04AtanDown ^ 2) 1 q11EdgeS003G006082F04AtanP1 q11EdgeS003G006082F04AtanP2 q11EdgeS003G006082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97f27caaabe81dc7 : q11EdgeS003G006082F04AtanP3 = N3.frac (30095260909675036508982076177546683351163657717510267563890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanP3_exact : (q11EdgeS003G006082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G006082F04AtanP3 = N3.frac (30095260909675036508982076177546683351163657717510267563890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_97f27caaabe81dc7
  have hBridge2 : q11EdgeS003G006082F04AtanP2 = N3.frac (96753215773441253911714467811531860650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_25476c6b89106fdf
  have hBridge3 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge10 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96753215773441253911714467811531860650625 : Int) * (311051789535828348225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (30095260909675036508982076177546683351163657717510267563890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F04AtanP2 * (q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (30095260909675036508982076177546683351163657717510267563890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30095260909675036508982076177546683351163657717510267563890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (30095260909675036508982076177546683351163657717510267563890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F04AtanP2 * (q11EdgeS003G006082F04AtanDown ^ 2)) = q11EdgeS003G006082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04AtanDown ^ 2) 2 q11EdgeS003G006082F04AtanP2 q11EdgeS003G006082F04AtanP3 q11EdgeS003G006082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_44f36c9b4e0db73e : q11EdgeS003G006082F04AtanP4 = N3.frac (9361184762502081457390775098084613741741932137696355698039651034815433248312890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanP4_exact : (q11EdgeS003G006082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G006082F04AtanP4 = N3.frac (9361184762502081457390775098084613741741932137696355698039651034815433248312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_44f36c9b4e0db73e
  have hBridge2 : q11EdgeS003G006082F04AtanP3 = N3.frac (30095260909675036508982076177546683351163657717510267563890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_97f27caaabe81dc7
  have hBridge3 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge10 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30095260909675036508982076177546683351163657717510267563890625 : Int) * (311051789535828348225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9361184762502081457390775098084613741741932137696355698039651034815433248312890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F04AtanP3 * (q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (9361184762502081457390775098084613741741932137696355698039651034815433248312890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9361184762502081457390775098084613741741932137696355698039651034815433248312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9361184762502081457390775098084613741741932137696355698039651034815433248312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F04AtanP3 * (q11EdgeS003G006082F04AtanDown ^ 2)) = q11EdgeS003G006082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04AtanDown ^ 2) 3 q11EdgeS003G006082F04AtanP3 q11EdgeS003G006082F04AtanP4 q11EdgeS003G006082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5200863fb8c552e8 : q11EdgeS003G006082F04AtanP5 = N3.frac (2911813272551800722265657091793969316901952910271762010217458777597694881238371425848820576568837890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanP5_exact : (q11EdgeS003G006082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G006082F04AtanP5 = N3.frac (2911813272551800722265657091793969316901952910271762010217458777597694881238371425848820576568837890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5200863fb8c552e8
  have hBridge2 : q11EdgeS003G006082F04AtanP4 = N3.frac (9361184762502081457390775098084613741741932137696355698039651034815433248312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_44f36c9b4e0db73e
  have hBridge3 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge10 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9361184762502081457390775098084613741741932137696355698039651034815433248312890625 : Int) * (311051789535828348225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2911813272551800722265657091793969316901952910271762010217458777597694881238371425848820576568837890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F04AtanP4 * (q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (2911813272551800722265657091793969316901952910271762010217458777597694881238371425848820576568837890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2911813272551800722265657091793969316901952910271762010217458777597694881238371425848820576568837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2911813272551800722265657091793969316901952910271762010217458777597694881238371425848820576568837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F04AtanP4 * (q11EdgeS003G006082F04AtanDown ^ 2)) = q11EdgeS003G006082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04AtanDown ^ 2) 4 q11EdgeS003G006082F04AtanP4 q11EdgeS003G006082F04AtanP5 q11EdgeS003G006082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e67736cacf138ba : q11EdgeS003G006082F04AtanP6 = N3.frac (905724729221414306003287883424020394573680171425693051648026705600642624942538449238250587483360105637165123066386962890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanP6_exact : (q11EdgeS003G006082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G006082F04AtanP6 = N3.frac (905724729221414306003287883424020394573680171425693051648026705600642624942538449238250587483360105637165123066386962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e67736cacf138ba
  have hBridge2 : q11EdgeS003G006082F04AtanP5 = N3.frac (2911813272551800722265657091793969316901952910271762010217458777597694881238371425848820576568837890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5200863fb8c552e8
  have hBridge3 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17636660385 : Int) * (17636660385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (311051789535828348225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F04AtanDown ^ 2) = (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanDown) := pow_two q11EdgeS003G006082F04AtanDown
  have hBridge10 : (q11EdgeS003G006082F04AtanDown ^ 2) = N3.frac (311051789535828348225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2911813272551800722265657091793969316901952910271762010217458777597694881238371425848820576568837890625 : Int) * (311051789535828348225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (905724729221414306003287883424020394573680171425693051648026705600642624942538449238250587483360105637165123066386962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F04AtanP5 * (q11EdgeS003G006082F04AtanDown ^ 2)) = N3.frac (905724729221414306003287883424020394573680171425693051648026705600642624942538449238250587483360105637165123066386962890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (905724729221414306003287883424020394573680171425693051648026705600642624942538449238250587483360105637165123066386962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (905724729221414306003287883424020394573680171425693051648026705600642624942538449238250587483360105637165123066386962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F04AtanP5 * (q11EdgeS003G006082F04AtanDown ^ 2)) = q11EdgeS003G006082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F04AtanDown ^ 2) 5 q11EdgeS003G006082F04AtanP5 q11EdgeS003G006082F04AtanP6 q11EdgeS003G006082F04AtanP5_exact hBridge19
def q11EdgeS003G006082F04AtanSeries : QI := ⟨((13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Rat) / (1001 * 2 ^ 507)), ((13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G006082F04AtanShifted : QI := ⟨((13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Rat) / (1001 * 2 ^ 507)), ((13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G006082F04AtanPositive : QI := ⟨((61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219 : Rat) / (95462799072265625 * 2 ^ 507)), ((61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G006082F04AtanValue : QI := ⟨((1691847598853 : Rat) / 1099511627776), ((1691847598855 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1dbe77d356abd0cf : q11EdgeS003G006082F04AtanSeries.lo = N3.frac (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8fe9ef71890d58f9 : q11EdgeS003G006082F04AtanSeries.hi = N3.frac (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanSeries_exact : atser q11EdgeS003G006082F04AtanRatio = q11EdgeS003G006082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082F04AtanRatio q11EdgeS003G006082F04AtanDown q11EdgeS003G006082F04AtanUp q11EdgeS003G006082F04AtanH0 q11EdgeS003G006082F04AtanP6 q11EdgeS003G006082F04AtanSeries
    q11EdgeS003G006082F04AtanDown_exact q11EdgeS003G006082F04AtanUp_exact q11EdgeS003G006082F04AtanH0_exact q11EdgeS003G006082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F04AtanDown = N3.frac (17636660385) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082F04AtanUp = N3.frac (35273320771) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082F04AtanH0 = N3.frac (194106514359509395092413342620743601601725009858318055677853060352476571314404313345194167997356583249417302659647164473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b1a455f05e61389d
  have hBridge7 : q11EdgeS003G006082F04AtanP6 = N3.frac (905724729221414306003287883424020394573680171425693051648026705600642624942538449238250587483360105637165123066386962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e67736cacf138ba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17636660385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17636660385 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G006082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (17636660385 : Int) * (194106514359509395092413342620743601601725009858318055677853060352476571314404313345194167997356583249417302659647164473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (3423390672274792996461679813844700757611366029031932515303815391369537681941381933048312812852013636513952716150954283738538502105 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanH0) = N3.frac (3423390672274792996461679813844700757611366029031932515303815391369537681941381933048312812852013636513952716150954283738538502105) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17636660385 : Int) * (905724729221414306003287883424020394573680171425693051648026705600642624942538449238250587483360105637165123066386962890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (15973959451574169584360455093334918650409694043043529615170511562088911413866480769019587562970754021780405309688596673493551025390625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanP6) = N3.frac (15973959451574169584360455093334918650409694043043529615170511562088911413866480769019587562970754021780405309688596673493551025390625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15973959451574169584360455093334918650409694043043529615170511562088911413866480769019587562970754021780405309688596673493551025390625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (15973959451574169584360455093334918650409694043043529615170511562088911413866480769019587562970754021780405309688596673493551025390625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanP6) / (13 : Rat)) = N3.frac (15973959451574169584360455093334918650409694043043529615170511562088911413866480769019587562970754021780405309688596673493551025390625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3423390672274792996461679813844700757611366029031932515303815391369537681941381933048312812852013636513952716150954283738538502105 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (15973959451574169584360455093334918650409694043043529615170511562088911413866480769019587562970754021780405309688596673493551025390625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanH0) - ((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanP6) / (13 : Rat))) = N3.frac (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3423390672274792996461679813844700757611366029031932515303815391369537681941381933048312812852013636513952716150954283738538502105 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (15973959451574169584360455093334918650409694043043529615170511562088911413866480769019587562970754021780405309688596673493551025390625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (13450532466607861625904921502158913433704576347580152246373022707655465634355937685433272105899587217190172659695609981093479423558499570408107052685704685 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanH0) + ((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanP6) / (13 : Rat))) = N3.frac (13450532466607861625904921502158913433704576347580152246373022707655465634355937685433272105899587217190172659695609981093479423558499570408107052685704685) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35273320771 : Int) * 549755813888 - (17636660385 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G006082F04AtanUp - q11EdgeS003G006082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((13450532466607861625904921502158913433704576347580152246373022707655465634355937685433272105899587217190172659695609981093479423558499570408107052685704685 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanH0) + ((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F04AtanUp - q11EdgeS003G006082F04AtanDown)) = N3.frac (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G006082F04AtanSeries.lo = N3.frac (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dbe77d356abd0cf
  have hBridge52 : q11EdgeS003G006082F04AtanSeries.hi = N3.frac (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fe9ef71890d58f9
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanH0) - ((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanP6) / (13 : Rat))) = q11EdgeS003G006082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanH0) + ((q11EdgeS003G006082F04AtanDown * q11EdgeS003G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F04AtanUp - q11EdgeS003G006082F04AtanDown)) = q11EdgeS003G006082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_124b78ae3d17966a : q11EdgeS003G006082F04AtanShifted.lo = N3.frac (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2cf660ce62b2c57e : q11EdgeS003G006082F04AtanShifted.hi = N3.frac (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanShifted_exact : atanS q11EdgeS003G006082F04AtanReduced = q11EdgeS003G006082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082F04AtanReduced q11EdgeS003G006082F04AtanRatio q11EdgeS003G006082F04AtanIndex q11EdgeS003G006082F04AtanSeries q11EdgeS003G006082F04AtanShifted
    q11EdgeS003G006082F04AtanIndex_exact q11EdgeS003G006082F04AtanRatio_exact q11EdgeS003G006082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F04AtanSeries.lo = N3.frac (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dbe77d356abd0cf
  have hBridge5 : q11EdgeS003G006082F04AtanSeries.hi = N3.frac (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fe9ef71890d58f9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G006082F04AtanSeries.lo) = N3.frac (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G006082F04AtanSeries.hi) = N3.frac (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G006082F04AtanShifted.lo = N3.frac (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_124b78ae3d17966a
  have hBridge17 : q11EdgeS003G006082F04AtanShifted.hi = N3.frac (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cf660ce62b2c57e
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G006082F04AtanSeries.lo) = q11EdgeS003G006082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G006082F04AtanSeries.hi) = q11EdgeS003G006082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G006082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5f008864137db3b2 : q11EdgeS003G006082F04AtanPositive.lo = N3.frac (61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2fd8043416212dc : q11EdgeS003G006082F04AtanPositive.hi = N3.frac (61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F04AtanPositive_exact : atanP q11EdgeS003G006082F04AtanMagnitude = q11EdgeS003G006082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082F04AtanMagnitude q11EdgeS003G006082F04AtanReduced q11EdgeS003G006082F04AtanShifted q11EdgeS003G006082F04AtanPositive
    q11EdgeS003G006082F04AtanReduced_exact q11EdgeS003G006082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F04AtanMagnitude = N3.frac (34738030610510070229429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (34738030610510070229429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33623603381460070229428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082F04AtanShifted.lo = N3.frac (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_124b78ae3d17966a
  have hBridge24 : q11EdgeS003G006082F04AtanShifted.hi = N3.frac (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cf660ce62b2c57e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (13450532466989315519809500142736669638175152455008661370006767351455516429837504715530755673494854112840386949628591763082313411536812976615988836571397613 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F04AtanShifted.hi) = N3.frac (61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (13450532466607861623444931746616491317713066263206574774209929825026762073619678904871579748164149178761156174998113861739297005866455682690100194775548435 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F04AtanShifted.lo) = N3.frac (61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082F04AtanPositive.lo = N3.frac (61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f008864137db3b2
  have hBridge46 : q11EdgeS003G006082F04AtanPositive.hi = N3.frac (61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2fd8043416212dc
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F04AtanShifted.hi) = q11EdgeS003G006082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F04AtanShifted.lo) = q11EdgeS003G006082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082F04AtanValue_exact : atanI q11EdgeS003G006082F04AtanArgument = q11EdgeS003G006082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082F04AtanArgument q11EdgeS003G006082F04AtanMagnitude q11EdgeS003G006082F04AtanPositive q11EdgeS003G006082F04AtanValue
    q11EdgeS003G006082F04AtanMagnitude_exact q11EdgeS003G006082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F04AtanArgument = N3.frac (34738030610510070229429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (34738030610510070229429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34738030610510070229429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F04AtanPositive.lo = N3.frac (61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f008864137db3b2
  have hBridge10 : q11EdgeS003G006082F04AtanPositive.hi = N3.frac (61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2fd8043416212dc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1691847598853 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31316334108618031718094517744902325174214189985096164859148016001884396744443410785014942797379392977716787848915583422464058977553598066758550846551731749133473697234944 rfl
  have hInt13 : (61546502540196136627142105817253451646490716174141515588646055533780949312874964402813660532100650734001009039442200833440122164131377534174120861661517325334889512077219 : Int) * 1099511627776 < ((1691847598853 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8682005716870713544151611240991556068081448297241577502580190290403566270706482152462515239952516950359842654156775355370736845229986875213883920501068250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G006082F04AtanPositive.lo) = N3.frac (1691847598853) 1099511627776 := root129_rdn_cert (1691847598853 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1691847598855 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31316334586459852158163289404993939393600214665759444642865921365866178977700442606088129117343662333200669238741457150341234982978365490365474381156103023354471207927807 rfl
  have hInt17 : (61546502540232514905727695546101218775250799948629747220561425243444891972534579117695203031705771930835539767456016249831510146594245020919691386356857023764539283568733 : Int) * 1099511627776 ≤ (1691847598855 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8682005239028893104082839580899941848695423616578297718862284926421784037449450331389328919988247594875961264330901627493560839805219451606960385896696976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G006082F04AtanPositive.hi) = N3.frac (1691847598855) 1099511627776 := root129_rup_cert (1691847598855 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082F04AtanValue.lo = N3.frac (1691847598853) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082F04AtanValue.hi = N3.frac (1691847598855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691847598853 : Int) * 1099511627776 = (1691847598853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082F04AtanPositive.lo) = q11EdgeS003G006082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691847598855 : Int) * 1099511627776 = (1691847598855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082F04AtanPositive.hi) = q11EdgeS003G006082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082F04 : EV := ⟨⟨((7407214812619 : Rat) / 1099511627776), ((7407214812903 : Rat) / 1099511627776)⟩, ⟨((4242977913367 : Rat) / 2199023255552), ((4242977913449 : Rat) / 2199023255552)⟩, ⟨((1691847598853 : Rat) / 1099511627776), ((1691847598855 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G006082F04AtU_exact : edge q11EdgeS003G006082F04U q11EdgeS003G006082Y = q11EdgeS003G006082F04 := by
  refine q11Edge082_exact q11EdgeS003G006082F04U q11EdgeS003G006082Y q11EdgeS003G006082F04LogArgument q11EdgeS003G006082F04AtanArgument q11EdgeS003G006082F04LogValue q11EdgeS003G006082F04AtanValue q11EdgeS003G006082F04
    q11EdgeS003G006082F04LogArgument_exact q11EdgeS003G006082F04AtanArgument_exact q11EdgeS003G006082F04LogValue_exact q11EdgeS003G006082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F04U = N3.frac (34738030610510070229429) (5047365536463761605000) := rfl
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
  have hInt17 : 0 < (5047365536463761605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047365536463761604999 rfl
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (34738030610510070229429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34738030610510070229429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082F04LogValue.lo = N3.frac (4242977913367) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G006082F04LogValue.hi = N3.frac (4242977913449) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4242977913367 : Int) * (2199023255552 : Int) = (4242977913367 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.lo) = N3.frac (4242977913367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4242977913449 : Int) * (2199023255552 : Int) = (4242977913449 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.hi) = N3.frac (4242977913449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082F04AtanValue.lo = N3.frac (1691847598853) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082F04AtanValue.hi = N3.frac (1691847598855) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4242977913367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2043954657815 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.lo) - (1 : Rat)) = N3.frac (2043954657815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2219854838791101602059824136192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34738030610510070229429 : Int) * (2043954657815 : Int) * (2219854838791101602059824136192000 : Int) = (14200591893934421227680834047567527 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.lo) - (1 : Rat))) = N3.frac (14200591893934421227680834047567527) (2219854838791101602059824136192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1691847598853 : Int) * (8671307964027740633046188032 : Int) = (2946001611819757419186953125 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082F04AtanValue.lo) = N3.frac (2946001611819757419186953125) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2219854838791101602059824136192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2219854838791101602059824136192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14200591893934421227680834047567527 : Int) * 8671307964027740633046188032 + (2946001611819757419186953125 : Int) * 2219854838791101602059824136192000) * (2219854838791101602059824136192000 : Int) = (14954768306560279126992694047567527 : Int) * 2219854838791101602059824136192000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F04AtanValue.lo)) = N3.frac (14954768306560279126992694047567527) (2219854838791101602059824136192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4242977913449 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2043954657897 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.hi) - (1 : Rat)) = N3.frac (2043954657897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34738030610510070229429 : Int) * (2043954657897 : Int) * (11099274193955508010299120680960000 : Int) = (71002959472520624648465995996650813 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.hi) - (1 : Rat))) = N3.frac (71002959472520624648465995996650813) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (1691847598855 : Int) * (8671307964027740633046188032 : Int) = (2946001611823240004277734375 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082F04AtanValue.hi) = N3.frac (2946001611823240004277734375) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((71002959472520624648465995996650813 : Int) * 8671307964027740633046188032 + (2946001611823240004277734375 : Int) * 11099274193955508010299120680960000) * (11099274193955508010299120680960000 : Int) = (74773841535654371853941495996650813 : Int) * 11099274193955508010299120680960000 * 8671307964027740633046188032 := rfl
  have hBridge77 : ((q11EdgeS003G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F04AtanValue.hi)) = N3.frac (74773841535654371853941495996650813) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2219854838791101602059824136192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7407214812619 : Int) * 2219854838791101602059824136192000 ≤ (14954768306560279126992694047567527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1617376598502308508998768841981952 rfl
  have hInt80 : (14954768306560279126992694047567527 : Int) * 1099511627776 < ((7407214812619 : Int)+1) * 2219854838791101602059824136192000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602478240288793093061055294210047 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F04AtanValue.lo))) = N3.frac (7407214812619) 1099511627776 := root129_rdn_cert (7407214812619 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11099274193955508010299120680960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7407214812903 : Int)-1) * 11099274193955508010299120680960000 < (74773841535654371853941495996650813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3872812637849700877877612157861887 rfl
  have hInt84 : (74773841535654371853941495996650813 : Int) * 1099511627776 ≤ (7407214812903 : Int) * 11099274193955508010299120680960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7226461556105807132421508523098112 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F04AtanValue.hi))) = N3.frac (7407214812903) 1099511627776 := root129_rup_cert (7407214812903 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082F04.g.lo = N3.frac (7407214812619) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7407214812619 : Int) * 1099511627776 = (7407214812619 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F04AtanValue.lo))) = q11EdgeS003G006082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082F04.g.hi = N3.frac (7407214812903) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7407214812903 : Int) * 1099511627776 = (7407214812903 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F04AtanValue.hi))) = q11EdgeS003G006082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082F04.l.lo = N3.frac (4242977913367) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4242977913367 : Int) * 2199023255552 = (4242977913367 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.lo) = q11EdgeS003G006082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082F04.l.hi = N3.frac (4242977913449) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4242977913449 : Int) * 2199023255552 = (4242977913449 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F04LogValue.hi) = q11EdgeS003G006082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082F04.a.lo = N3.frac (1691847598853) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691847598853 : Int) * 1099511627776 = (1691847598853 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082F04AtanValue.lo = q11EdgeS003G006082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082F04.a.hi = N3.frac (1691847598855) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691847598855 : Int) * 1099511627776 = (1691847598855 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G006082F04AtanValue.hi = q11EdgeS003G006082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082F04_exact : edge (q11EdgeS003G006082X + frequencyEdge 4) q11EdgeS003G006082Y = q11EdgeS003G006082F04 := by
  rw [q11EdgeS003G006082F04U_exact]
  exact q11EdgeS003G006082F04AtU_exact

end Li2Lean.P0.Q11Data
end
