/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G035.Coordinates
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
def q11EdgeS003G035082P05U : Rat := ((3702938398957399771637 : Rat) / 2622475225363441502500)
def q11EdgeS003G035082P05LogArgument : Rat := ((15317433609794250116329396557782579749659769 : Rat) / 6877376307645033297218140850739457506250000)
def q11EdgeS003G035082P05AtanArgument : Rat := ((284841415304415367049 : Rat) / 97473432075000000000)
theorem q11EdgeS003G035082P05U_exact : q11EdgeS003G035082X - pinnedEdge 5 = q11EdgeS003G035082P05U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 32 - (28 : Int) * 5244950450726883005000) * (2622475225363441502500 : Int) = (3702938398957399771637 : Int) * 5244950450726883005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G035082X - pinnedEdge 5) = N3.frac (3702938398957399771637) (2622475225363441502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082P05U = N3.frac (3702938398957399771637) (2622475225363441502500) := rfl
  have hInt9 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3702938398957399771637 : Int) * 2622475225363441502500 = (3702938398957399771637 : Int) * 2622475225363441502500 := rfl
  have hBridge12 : (q11EdgeS003G035082X - pinnedEdge 5) = q11EdgeS003G035082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082P05LogArgument_exact : q11EdgeS003G035082P05U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082P05LogArgument := by
  have hBridge1 : q11EdgeS003G035082P05U = N3.frac (3702938398957399771637) (2622475225363441502500) := rfl
  have hInt2 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3702938398957399771637 : Int) * (3702938398957399771637 : Int) * (6877376307645033297218140850739457506250000 : Int) = (13711752786473191158178771557782579749659769 : Int) * 2622475225363441502500 * 2622475225363441502500 := rfl
  have hBridge6 : (q11EdgeS003G035082P05U * q11EdgeS003G035082P05U) = N3.frac (13711752786473191158178771557782579749659769) (6877376307645033297218140850739457506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05U ^ 2) = (q11EdgeS003G035082P05U * q11EdgeS003G035082P05U) := pow_two q11EdgeS003G035082P05U
  have hBridge8 : (q11EdgeS003G035082P05U ^ 2) = N3.frac (13711752786473191158178771557782579749659769) (6877376307645033297218140850739457506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt10 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506861846790000000 : Int) * (506861846790000000 : Int) * (1100380209223205327554902536118313201 : Int) = (256908931731369433304100000000000000 : Int) * 1048990090145376601 * 1048990090145376601 := rfl
  have hBridge14 : (q11EdgeS003G035082Y * q11EdgeS003G035082Y) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G035082Y ^ 2) = (q11EdgeS003G035082Y * q11EdgeS003G035082Y) := pow_two q11EdgeS003G035082Y
  have hBridge16 : (q11EdgeS003G035082Y ^ 2) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := hBridge15.trans hBridge14
  have hInt17 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13711752786473191158178771557782579749659769 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 6877376307645033297218140850739457506250000) * (6877376307645033297218140850739457506250000 : Int) = (15317433609794250116329396557782579749659769 : Int) * 6877376307645033297218140850739457506250000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082P05U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (15317433609794250116329396557782579749659769) (6877376307645033297218140850739457506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082P05LogArgument = N3.frac (15317433609794250116329396557782579749659769) (6877376307645033297218140850739457506250000) := rfl
  have hInt23 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15317433609794250116329396557782579749659769 : Int) * 6877376307645033297218140850739457506250000 = (15317433609794250116329396557782579749659769 : Int) * 6877376307645033297218140850739457506250000 := rfl
  have hBridge26 : ((q11EdgeS003G035082P05U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082P05AtanArgument_exact : q11EdgeS003G035082P05U / q11EdgeS003G035082Y = q11EdgeS003G035082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G035082P05U = N3.frac (3702938398957399771637) (2622475225363441502500) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97473432075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3702938398957399771637 : Int) * 1048990090145376601 * (97473432075000000000 : Int) = (284841415304415367049 : Int) * 2622475225363441502500 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082P05U / q11EdgeS003G035082Y) = N3.frac (284841415304415367049) (97473432075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082P05AtanArgument = N3.frac (284841415304415367049) (97473432075000000000) := rfl
  have hInt10 : (97473432075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (97473432075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (284841415304415367049 : Int) * 97473432075000000000 = (284841415304415367049 : Int) * 97473432075000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082P05U / q11EdgeS003G035082Y) = q11EdgeS003G035082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082P05LogK : Int := 1
def q11EdgeS003G035082P05LogDown : Rat := ((1224427427573 : Rat) / 1099511627776)
def q11EdgeS003G035082P05LogUp : Rat := ((612213713787 : Rat) / 549755813888)
def q11EdgeS003G035082P05LogY : Rat := ((124915799797 : Rat) / 2323939055349)
theorem q11EdgeS003G035082P05LogK_exact : logRed q11EdgeS003G035082P05LogArgument = q11EdgeS003G035082P05LogK := by
  have hBridge1 : q11EdgeS003G035082P05LogArgument = N3.frac (15317433609794250116329396557782579749659769) (6877376307645033297218140850739457506250000) := rfl
  have hInt2 : (6877376307645033297218140850739457506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2173955852788485555585125484430054698444329 : Int) * 15317433609794250116329396557782579749659769 + (-4841879076573858979447131562040860883796214 : Int) * 6877376307645033297218140850739457506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082P05LogArgument.num = (15317433609794250116329396557782579749659769 : Int) ∧ q11EdgeS003G035082P05LogArgument.den = (6877376307645033297218140850739457506250000 : Nat) := N3.canonical hInt2 (2173955852788485555585125484430054698444329) (-4841879076573858979447131562040860883796214) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 15317433609794250116329396557782579749659769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (15317433609794250116329396557782579749659769 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 15317433609794250116329396557782579749659769 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6877376307645033297218140850739457506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6877376307645033297218140850739457506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6877376307645033297218140850739457506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13754752615290066594436281701478915012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15317433609794250116329396557782579749659769 : Int) * 1 * (13754752615290066594436281701478915012500000 : Int) = (15317433609794250116329396557782579749659769 : Int) * 6877376307645033297218140850739457506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082P05LogArgument / pow2z (1 : Int)) = N3.frac (15317433609794250116329396557782579749659769) (13754752615290066594436281701478915012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13754752615290066594436281701478915012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13754752615290066594436281701478915012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (15317433609794250116329396557782579749659769 : Int) * 3 ≤ (4 : Int) * 13754752615290066594436281701478915012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9066709631777516028756937132567920801020693 rfl
  have hBridge42 : (q11EdgeS003G035082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13754752615290066594436281701478915012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13754752615290066594436281701478915012499999 rfl
  have hInt45 : (2 : Int) * 13754752615290066594436281701478915012500000 ≤ (15317433609794250116329396557782579749659769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442795598802617160115626270389909223979307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G035082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15317433609794250116329396557782579749659769 : Int) - (Nat.log2 6877376307645033297218140850739457506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G035082P05LogDown_exact : rdn (q11EdgeS003G035082P05LogArgument / pow2z q11EdgeS003G035082P05LogK) = q11EdgeS003G035082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P05LogArgument = N3.frac (15317433609794250116329396557782579749659769) (6877376307645033297218140850739457506250000) := rfl
  have hInt10 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13754752615290066594436281701478915012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15317433609794250116329396557782579749659769 : Int) * 1 * (13754752615290066594436281701478915012500000 : Int) = (15317433609794250116329396557782579749659769 : Int) * 6877376307645033297218140850739457506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P05LogArgument / pow2z q11EdgeS003G035082P05LogK) = N3.frac (15317433609794250116329396557782579749659769) (13754752615290066594436281701478915012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13754752615290066594436281701478915012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1224427427573 : Int) * 13754752615290066594436281701478915012500000 ≤ (15317433609794250116329396557782579749659769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13077214405135089646336083190481055707643744 rfl
  have hInt18 : (15317433609794250116329396557782579749659769 : Int) * 1099511627776 < ((1224427427573 : Int)+1) * 13754752615290066594436281701478915012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677538210154976948100198510997859304856255 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082P05LogArgument / pow2z q11EdgeS003G035082P05LogK)) = N3.frac (1224427427573) 1099511627776 := root129_rdn_cert (1224427427573 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P05LogDown = N3.frac (1224427427573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1224427427573 : Int) * 1099511627776 = (1224427427573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082P05LogArgument / pow2z q11EdgeS003G035082P05LogK)) = q11EdgeS003G035082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P05LogUp_exact : rup (q11EdgeS003G035082P05LogArgument / pow2z q11EdgeS003G035082P05LogK) = q11EdgeS003G035082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P05LogArgument = N3.frac (15317433609794250116329396557782579749659769) (6877376307645033297218140850739457506250000) := rfl
  have hInt10 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13754752615290066594436281701478915012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15317433609794250116329396557782579749659769 : Int) * 1 * (13754752615290066594436281701478915012500000 : Int) = (15317433609794250116329396557782579749659769 : Int) * 6877376307645033297218140850739457506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P05LogArgument / pow2z q11EdgeS003G035082P05LogK) = N3.frac (15317433609794250116329396557782579749659769) (13754752615290066594436281701478915012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13754752615290066594436281701478915012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1224427427574 : Int)-1) * 13754752615290066594436281701478915012500000 < (15317433609794250116329396557782579749659769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13077214405135089646336083190481055707643743 rfl
  have hInt18 : (15317433609794250116329396557782579749659769 : Int) * 1099511627776 ≤ (1224427427574 : Int) * 13754752615290066594436281701478915012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677538210154976948100198510997859304856256 rfl
  have hBridge19 : (rup (q11EdgeS003G035082P05LogArgument / pow2z q11EdgeS003G035082P05LogK)) = N3.frac (1224427427574) 1099511627776 := root129_rup_cert (1224427427574 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P05LogUp = N3.frac (612213713787) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1224427427574 : Int) * 549755813888 = (612213713787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082P05LogArgument / pow2z q11EdgeS003G035082P05LogK)) = q11EdgeS003G035082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P05LogY_exact : logCoordinate q11EdgeS003G035082P05LogDown = q11EdgeS003G035082P05LogY := by
  have hBridge1 : q11EdgeS003G035082P05LogDown = N3.frac (1224427427573) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1224427427573 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (124915799797 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082P05LogDown - (1 : Rat)) = N3.frac (124915799797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1224427427573 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2323939055349 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082P05LogDown + (1 : Rat)) = N3.frac (2323939055349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124915799797 : Int) * 1099511627776 * (2323939055349 : Int) = (124915799797 : Int) * 1099511627776 * (2323939055349 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082P05LogDown - (1 : Rat)) / (q11EdgeS003G035082P05LogDown + (1 : Rat))) = N3.frac (124915799797) (2323939055349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082P05LogDown = ((q11EdgeS003G035082P05LogDown - (1 : Rat)) / (q11EdgeS003G035082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082P05LogDown = N3.frac (124915799797) (2323939055349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt23 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124915799797 : Int) * 2323939055349 = (124915799797 : Int) * 2323939055349 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082P05LogDown = q11EdgeS003G035082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082P05LogH0 : Rat := ((590208700715544196397984658073352048170525137377279290626480835410940649804418963664934610164229978652593987964364231772266084 : Rat) / 589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795)
def q11EdgeS003G035082P05LogH1 : Rat := ((36456071823226929959307209930781893264605482193618711818173814881202078355743628922690854775159512121 : Rat) / 109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795)
def q11EdgeS003G035082P05LogH2 : Rat := ((4051494417533369803374636664962266104495791875034955152839544392972321386784 : Rat) / 20215658033743934078057302947987406157232512821149996499185932831402636109795)
def q11EdgeS003G035082P05LogH3 : Rat := ((107188333878668019211113098623664501075830979107885 : Rat) / 748632037897952501600332659879740026883964696765759)
def q11EdgeS003G035082P05LogH4 : Rat := ((2205483543558916481770396 : Rat) / 19802540020913475780209937)
def q11EdgeS003G035082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P05LogP1 : Rat := ((15603957038924185241209 : Rat) / 5400692732976402485511801)
def q11EdgeS003G035082P05LogP2 : Rat := ((243483475272591627042811924717952537511781681 : Rat) / 29167481996024123438973999735574286761712910263601)
def q11EdgeS003G035082P05LogP3 : Rat := ((3799305687841478921619761939878136568672007284332360451534332492329 : Rat) / 157524608055147538270576386607694073952461138866103868824825450634306255401)
def q11EdgeS003G035082P05LogP4 : Rat := ((59284202730818738290881837537378430866442171778728785643748912982734769790069883007185761 : Rat) / 850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201)
def q11EdgeS003G035082P05LogP5 : Rat := ((925068152498567456056950712213164429817616000030516802827943486777353529041051018332719681049298300810055225049 : Rat) / 4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001)
def q11EdgeS003G035082P05LogP6 : Rat := ((14434723709664613274509264355060670162911593950853763275129887996348215983146994401745379414631013065334029626426352173116520843844241 : Rat) / 24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801)
theorem q11EdgeS003G035082P05LogH6_exact : hsum (q11EdgeS003G035082P05LogY ^ 2) 6 0 = q11EdgeS003G035082P05LogH6 := by
  have hBridge1 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt2 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge6 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge8 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082P05LogH5_exact : hsum (q11EdgeS003G035082P05LogY ^ 2) 5 1 = q11EdgeS003G035082P05LogH5 := by
  have hBridge1 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt2 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge6 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge8 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15603957038924185241209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5400692732976402485511801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH6)) = q11EdgeS003G035082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 5 0 q11EdgeS003G035082P05LogH6 q11EdgeS003G035082P05LogH5 q11EdgeS003G035082P05LogH6_exact hBridge32
theorem q11EdgeS003G035082P05LogH4_exact : hsum (q11EdgeS003G035082P05LogY ^ 2) 4 2 = q11EdgeS003G035082P05LogH4 := by
  have hBridge1 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt2 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge6 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge8 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P05LogH4 = N3.frac (2205483543558916481770396) (19802540020913475780209937) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59407620062740427340629811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15603957038924185241209 : Int) * (1 : Int) * (59407620062740427340629811 : Int) = (15603957038924185241209 : Int) * 5400692732976402485511801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH5) = N3.frac (15603957038924185241209) (59407620062740427340629811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59407620062740427340629811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19802540020913475780209937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59407620062740427340629811 + (15603957038924185241209 : Int) * 9) * (19802540020913475780209937 : Int) = (2205483543558916481770396 : Int) * 9 * 59407620062740427340629811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH5)) = N3.frac (2205483543558916481770396) (19802540020913475780209937) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19802540020913475780209937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19802540020913475780209937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2205483543558916481770396 : Int) * 19802540020913475780209937 = (2205483543558916481770396 : Int) * 19802540020913475780209937 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH5)) = q11EdgeS003G035082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 4 1 q11EdgeS003G035082P05LogH5 q11EdgeS003G035082P05LogH4 q11EdgeS003G035082P05LogH5_exact hBridge32
theorem q11EdgeS003G035082P05LogH3_exact : hsum (q11EdgeS003G035082P05LogY ^ 2) 3 3 = q11EdgeS003G035082P05LogH3 := by
  have hBridge1 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt2 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge6 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge8 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P05LogH3 = N3.frac (107188333878668019211113098623664501075830979107885) (748632037897952501600332659879740026883964696765759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P05LogH4 = N3.frac (2205483543558916481770396) (19802540020913475780209937) := rfl
  have hInt19 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19802540020913475780209937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106947433985421785942904665697105718126280670966537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15603957038924185241209 : Int) * (2205483543558916481770396 : Int) * (106947433985421785942904665697105718126280670966537 : Int) = (34414270463747609744061846651254707078615448764 : Int) * 5400692732976402485511801 * 19802540020913475780209937 := rfl
  have hBridge23 : ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH4) = N3.frac (34414270463747609744061846651254707078615448764) (106947433985421785942904665697105718126280670966537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106947433985421785942904665697105718126280670966537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (748632037897952501600332659879740026883964696765759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106947433985421785942904665697105718126280670966537 + (34414270463747609744061846651254707078615448764 : Int) * 7) * (748632037897952501600332659879740026883964696765759 : Int) = (107188333878668019211113098623664501075830979107885 : Int) * 7 * 106947433985421785942904665697105718126280670966537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH4)) = N3.frac (107188333878668019211113098623664501075830979107885) (748632037897952501600332659879740026883964696765759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (748632037897952501600332659879740026883964696765759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (748632037897952501600332659879740026883964696765759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107188333878668019211113098623664501075830979107885 : Int) * 748632037897952501600332659879740026883964696765759 = (107188333878668019211113098623664501075830979107885 : Int) * 748632037897952501600332659879740026883964696765759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH4)) = q11EdgeS003G035082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 3 2 q11EdgeS003G035082P05LogH4 q11EdgeS003G035082P05LogH3 q11EdgeS003G035082P05LogH4_exact hBridge32
theorem q11EdgeS003G035082P05LogH2_exact : hsum (q11EdgeS003G035082P05LogY ^ 2) 2 4 = q11EdgeS003G035082P05LogH2 := by
  have hBridge1 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt2 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge6 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge8 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P05LogH2 = N3.frac (4051494417533369803374636664962266104495791875034955152839544392972321386784) (20215658033743934078057302947987406157232512821149996499185932831402636109795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P05LogH3 = N3.frac (107188333878668019211113098623664501075830979107885) (748632037897952501600332659879740026883964696765759) := rfl
  have hInt19 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (748632037897952501600332659879740026883964696765759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4043131606748786815611460589597481231446502564229999299837186566280527221959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15603957038924185241209 : Int) * (107188333878668019211113098623664501075830979107885 : Int) * (4043131606748786815611460589597481231446502564229999299837186566280527221959 : Int) = (1672562156916597552635215072956974609857862160991170600471565338358832965 : Int) * 5400692732976402485511801 * 748632037897952501600332659879740026883964696765759 := rfl
  have hBridge23 : ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH3) = N3.frac (1672562156916597552635215072956974609857862160991170600471565338358832965) (4043131606748786815611460589597481231446502564229999299837186566280527221959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4043131606748786815611460589597481231446502564229999299837186566280527221959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20215658033743934078057302947987406157232512821149996499185932831402636109795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4043131606748786815611460589597481231446502564229999299837186566280527221959 + (1672562156916597552635215072956974609857862160991170600471565338358832965 : Int) * 5) * (20215658033743934078057302947987406157232512821149996499185932831402636109795 : Int) = (4051494417533369803374636664962266104495791875034955152839544392972321386784 : Int) * 5 * 4043131606748786815611460589597481231446502564229999299837186566280527221959 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH3)) = N3.frac (4051494417533369803374636664962266104495791875034955152839544392972321386784) (20215658033743934078057302947987406157232512821149996499185932831402636109795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20215658033743934078057302947987406157232512821149996499185932831402636109795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20215658033743934078057302947987406157232512821149996499185932831402636109795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4051494417533369803374636664962266104495791875034955152839544392972321386784 : Int) * 20215658033743934078057302947987406157232512821149996499185932831402636109795 = (4051494417533369803374636664962266104495791875034955152839544392972321386784 : Int) * 20215658033743934078057302947987406157232512821149996499185932831402636109795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH3)) = q11EdgeS003G035082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 2 3 q11EdgeS003G035082P05LogH3 q11EdgeS003G035082P05LogH2 q11EdgeS003G035082P05LogH3_exact hBridge32
theorem q11EdgeS003G035082P05LogH1_exact : hsum (q11EdgeS003G035082P05LogY ^ 2) 1 5 = q11EdgeS003G035082P05LogH1 := by
  have hBridge1 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt2 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge6 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge8 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P05LogH1 = N3.frac (36456071823226929959307209930781893264605482193618711818173814881202078355743628922690854775159512121) (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P05LogH2 = N3.frac (4051494417533369803374636664962266104495791875034955152839544392972321386784) (20215658033743934078057302947987406157232512821149996499185932831402636109795) := rfl
  have hInt19 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20215658033743934078057302947987406157232512821149996499185932831402636109795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15603957038924185241209 : Int) * (4051494417533369803374636664962266104495791875034955152839544392972321386784 : Int) * (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 : Int) = (63219344834631867688749332269469185674076842288501593166519616828667403838598905311097640424781856 : Int) * 5400692732976402485511801 * 20215658033743934078057302947987406157232512821149996499185932831402636109795 := rfl
  have hBridge23 : ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH2) = N3.frac (63219344834631867688749332269469185674076842288501593166519616828667403838598905311097640424781856) (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 + (63219344834631867688749332269469185674076842288501593166519616828667403838598905311097640424781856 : Int) * 3) * (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 : Int) = (36456071823226929959307209930781893264605482193618711818173814881202078355743628922690854775159512121 : Int) * 3 * 109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH2)) = N3.frac (36456071823226929959307209930781893264605482193618711818173814881202078355743628922690854775159512121) (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36456071823226929959307209930781893264605482193618711818173814881202078355743628922690854775159512121 : Int) * 109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 = (36456071823226929959307209930781893264605482193618711818173814881202078355743628922690854775159512121 : Int) * 109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH2)) = q11EdgeS003G035082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 1 4 q11EdgeS003G035082P05LogH2 q11EdgeS003G035082P05LogH1 q11EdgeS003G035082P05LogH2_exact hBridge32
theorem q11EdgeS003G035082P05LogH0_exact : hsum (q11EdgeS003G035082P05LogY ^ 2) 0 6 = q11EdgeS003G035082P05LogH0 := by
  have hBridge1 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt2 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge6 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge8 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P05LogH0 = N3.frac (590208700715544196397984658073352048170525137377279290626480835410940649804418963664934610164229978652593987964364231772266084) (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P05LogH1 = N3.frac (36456071823226929959307209930781893264605482193618711818173814881202078355743628922690854775159512121) (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795) := rfl
  have hInt19 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15603957038924185241209 : Int) * (36456071823226929959307209930781893264605482193618711818173814881202078355743628922690854775159512121 : Int) * (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 : Int) = (568858978537567509141146400676754498613617974389219486987020338645097130515204722716957365073568213166843440768997144194289 : Int) * 5400692732976402485511801 * 109178557435176894274855381795537272236794216053990630675021885793120232855715090052139271404204190795 := rfl
  have hBridge23 : ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH1) = N3.frac (568858978537567509141146400676754498613617974389219486987020338645097130515204722716957365073568213166843440768997144194289) (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 + (568858978537567509141146400676754498613617974389219486987020338645097130515204722716957365073568213166843440768997144194289 : Int) * 1) * (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 : Int) = (590208700715544196397984658073352048170525137377279290626480835410940649804418963664934610164229978652593987964364231772266084 : Int) * 1 * 589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH1)) = N3.frac (590208700715544196397984658073352048170525137377279290626480835410940649804418963664934610164229978652593987964364231772266084) (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (590208700715544196397984658073352048170525137377279290626480835410940649804418963664934610164229978652593987964364231772266084 : Int) * 589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 = (590208700715544196397984658073352048170525137377279290626480835410940649804418963664934610164229978652593987964364231772266084 : Int) * 589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P05LogY ^ 2) * q11EdgeS003G035082P05LogH1)) = q11EdgeS003G035082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 0 5 q11EdgeS003G035082P05LogH1 q11EdgeS003G035082P05LogH0 q11EdgeS003G035082P05LogH1_exact hBridge32
theorem q11EdgeS003G035082P05LogP0_exact : (q11EdgeS003G035082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P05LogP0 := by
  have hBridge1 : q11EdgeS003G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082P05LogP1_exact : (q11EdgeS003G035082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P05LogP1 := by
  have hBridge1 : q11EdgeS003G035082P05LogP1 = N3.frac (15603957038924185241209) (5400692732976402485511801) := rfl
  have hBridge2 : q11EdgeS003G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt4 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge8 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge10 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15603957038924185241209 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 1 * 5400692732976402485511801 := rfl
  have hBridge15 : (q11EdgeS003G035082P05LogP0 * (q11EdgeS003G035082P05LogY ^ 2)) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15603957038924185241209 : Int) * 5400692732976402485511801 = (15603957038924185241209 : Int) * 5400692732976402485511801 := rfl
  have hBridge19 : (q11EdgeS003G035082P05LogP0 * (q11EdgeS003G035082P05LogY ^ 2)) = q11EdgeS003G035082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 0 q11EdgeS003G035082P05LogP0 q11EdgeS003G035082P05LogP1 q11EdgeS003G035082P05LogP0_exact hBridge19
theorem q11EdgeS003G035082P05LogP2_exact : (q11EdgeS003G035082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P05LogP2 := by
  have hBridge1 : q11EdgeS003G035082P05LogP2 = N3.frac (243483475272591627042811924717952537511781681) (29167481996024123438973999735574286761712910263601) := rfl
  have hBridge2 : q11EdgeS003G035082P05LogP1 = N3.frac (15603957038924185241209) (5400692732976402485511801) := rfl
  have hBridge3 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt4 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge8 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge10 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge9.trans hBridge8
  have hInt11 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29167481996024123438973999735574286761712910263601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15603957038924185241209 : Int) * (15603957038924185241209 : Int) * (29167481996024123438973999735574286761712910263601 : Int) = (243483475272591627042811924717952537511781681 : Int) * 5400692732976402485511801 * 5400692732976402485511801 := rfl
  have hBridge15 : (q11EdgeS003G035082P05LogP1 * (q11EdgeS003G035082P05LogY ^ 2)) = N3.frac (243483475272591627042811924717952537511781681) (29167481996024123438973999735574286761712910263601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29167481996024123438973999735574286761712910263601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29167481996024123438973999735574286761712910263601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243483475272591627042811924717952537511781681 : Int) * 29167481996024123438973999735574286761712910263601 = (243483475272591627042811924717952537511781681 : Int) * 29167481996024123438973999735574286761712910263601 := rfl
  have hBridge19 : (q11EdgeS003G035082P05LogP1 * (q11EdgeS003G035082P05LogY ^ 2)) = q11EdgeS003G035082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 1 q11EdgeS003G035082P05LogP1 q11EdgeS003G035082P05LogP2 q11EdgeS003G035082P05LogP1_exact hBridge19
theorem q11EdgeS003G035082P05LogP3_exact : (q11EdgeS003G035082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P05LogP3 := by
  have hBridge1 : q11EdgeS003G035082P05LogP3 = N3.frac (3799305687841478921619761939878136568672007284332360451534332492329) (157524608055147538270576386607694073952461138866103868824825450634306255401) := rfl
  have hBridge2 : q11EdgeS003G035082P05LogP2 = N3.frac (243483475272591627042811924717952537511781681) (29167481996024123438973999735574286761712910263601) := rfl
  have hBridge3 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt4 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge8 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge10 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge9.trans hBridge8
  have hInt11 : (29167481996024123438973999735574286761712910263601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157524608055147538270576386607694073952461138866103868824825450634306255401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243483475272591627042811924717952537511781681 : Int) * (15603957038924185241209 : Int) * (157524608055147538270576386607694073952461138866103868824825450634306255401 : Int) = (3799305687841478921619761939878136568672007284332360451534332492329 : Int) * 29167481996024123438973999735574286761712910263601 * 5400692732976402485511801 := rfl
  have hBridge15 : (q11EdgeS003G035082P05LogP2 * (q11EdgeS003G035082P05LogY ^ 2)) = N3.frac (3799305687841478921619761939878136568672007284332360451534332492329) (157524608055147538270576386607694073952461138866103868824825450634306255401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157524608055147538270576386607694073952461138866103868824825450634306255401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157524608055147538270576386607694073952461138866103868824825450634306255401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3799305687841478921619761939878136568672007284332360451534332492329 : Int) * 157524608055147538270576386607694073952461138866103868824825450634306255401 = (3799305687841478921619761939878136568672007284332360451534332492329 : Int) * 157524608055147538270576386607694073952461138866103868824825450634306255401 := rfl
  have hBridge19 : (q11EdgeS003G035082P05LogP2 * (q11EdgeS003G035082P05LogY ^ 2)) = q11EdgeS003G035082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 2 q11EdgeS003G035082P05LogP2 q11EdgeS003G035082P05LogP3 q11EdgeS003G035082P05LogP2_exact hBridge19
theorem q11EdgeS003G035082P05LogP4_exact : (q11EdgeS003G035082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P05LogP4 := by
  have hBridge1 : q11EdgeS003G035082P05LogP4 = N3.frac (59284202730818738290881837537378430866442171778728785643748912982734769790069883007185761) (850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201) := rfl
  have hBridge2 : q11EdgeS003G035082P05LogP3 = N3.frac (3799305687841478921619761939878136568672007284332360451534332492329) (157524608055147538270576386607694073952461138866103868824825450634306255401) := rfl
  have hBridge3 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt4 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge8 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge10 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge9.trans hBridge8
  have hInt11 : (157524608055147538270576386607694073952461138866103868824825450634306255401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3799305687841478921619761939878136568672007284332360451534332492329 : Int) * (15603957038924185241209 : Int) * (850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201 : Int) = (59284202730818738290881837537378430866442171778728785643748912982734769790069883007185761 : Int) * 157524608055147538270576386607694073952461138866103868824825450634306255401 * 5400692732976402485511801 := rfl
  have hBridge15 : (q11EdgeS003G035082P05LogP3 * (q11EdgeS003G035082P05LogY ^ 2)) = N3.frac (59284202730818738290881837537378430866442171778728785643748912982734769790069883007185761) (850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59284202730818738290881837537378430866442171778728785643748912982734769790069883007185761 : Int) * 850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201 = (59284202730818738290881837537378430866442171778728785643748912982734769790069883007185761 : Int) * 850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201 := rfl
  have hBridge19 : (q11EdgeS003G035082P05LogP3 * (q11EdgeS003G035082P05LogY ^ 2)) = q11EdgeS003G035082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 3 q11EdgeS003G035082P05LogP3 q11EdgeS003G035082P05LogP4 q11EdgeS003G035082P05LogP3_exact hBridge19
theorem q11EdgeS003G035082P05LogP5_exact : (q11EdgeS003G035082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P05LogP5 := by
  have hBridge1 : q11EdgeS003G035082P05LogP5 = N3.frac (925068152498567456056950712213164429817616000030516802827943486777353529041051018332719681049298300810055225049) (4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001) := rfl
  have hBridge2 : q11EdgeS003G035082P05LogP4 = N3.frac (59284202730818738290881837537378430866442171778728785643748912982734769790069883007185761) (850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201) := rfl
  have hBridge3 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt4 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge8 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge10 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge9.trans hBridge8
  have hInt11 : (850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59284202730818738290881837537378430866442171778728785643748912982734769790069883007185761 : Int) * (15603957038924185241209 : Int) * (4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001 : Int) = (925068152498567456056950712213164429817616000030516802827943486777353529041051018332719681049298300810055225049 : Int) * 850742005988391383959912065939251471975019865355771148117053655530807009265312390016669647305487201 * 5400692732976402485511801 := rfl
  have hBridge15 : (q11EdgeS003G035082P05LogP4 * (q11EdgeS003G035082P05LogY ^ 2)) = N3.frac (925068152498567456056950712213164429817616000030516802827943486777353529041051018332719681049298300810055225049) (4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (925068152498567456056950712213164429817616000030516802827943486777353529041051018332719681049298300810055225049 : Int) * 4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001 = (925068152498567456056950712213164429817616000030516802827943486777353529041051018332719681049298300810055225049 : Int) * 4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001 := rfl
  have hBridge19 : (q11EdgeS003G035082P05LogP4 * (q11EdgeS003G035082P05LogY ^ 2)) = q11EdgeS003G035082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 4 q11EdgeS003G035082P05LogP4 q11EdgeS003G035082P05LogP5 q11EdgeS003G035082P05LogP4_exact hBridge19
theorem q11EdgeS003G035082P05LogP6_exact : (q11EdgeS003G035082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P05LogP6 := by
  have hBridge1 : q11EdgeS003G035082P05LogP6 = N3.frac (14434723709664613274509264355060670162911593950853763275129887996348215983146994401745379414631013065334029626426352173116520843844241) (24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801) := rfl
  have hBridge2 : q11EdgeS003G035082P05LogP5 = N3.frac (925068152498567456056950712213164429817616000030516802827943486777353529041051018332719681049298300810055225049) (4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001) := rfl
  have hBridge3 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hInt4 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge8 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge10 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge9.trans hBridge8
  have hInt11 : (4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (925068152498567456056950712213164429817616000030516802827943486777353529041051018332719681049298300810055225049 : Int) * (15603957038924185241209 : Int) * (24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801 : Int) = (14434723709664613274509264355060670162911593950853763275129887996348215983146994401745379414631013065334029626426352173116520843844241 : Int) * 4594596169379272432900079311735132158482427423918623930957094662901004306549899420328968723110309691735795931352690139959001 * 5400692732976402485511801 := rfl
  have hBridge15 : (q11EdgeS003G035082P05LogP5 * (q11EdgeS003G035082P05LogY ^ 2)) = N3.frac (14434723709664613274509264355060670162911593950853763275129887996348215983146994401745379414631013065334029626426352173116520843844241) (24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14434723709664613274509264355060670162911593950853763275129887996348215983146994401745379414631013065334029626426352173116520843844241 : Int) * 24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801 = (14434723709664613274509264355060670162911593950853763275129887996348215983146994401745379414631013065334029626426352173116520843844241 : Int) * 24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801 := rfl
  have hBridge19 : (q11EdgeS003G035082P05LogP5 * (q11EdgeS003G035082P05LogY ^ 2)) = q11EdgeS003G035082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05LogY ^ 2) 5 q11EdgeS003G035082P05LogP5 q11EdgeS003G035082P05LogP6 q11EdgeS003G035082P05LogP5_exact hBridge19
def q11EdgeS003G035082P05LogPositive : QI := ⟨((880438776823 : Rat) / 1099511627776), ((880438776825 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082P05LogPositive_exact : logPos q11EdgeS003G035082P05LogArgument q11EdgeS003G035082P05LogK = q11EdgeS003G035082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082P05LogArgument q11EdgeS003G035082P05LogK q11EdgeS003G035082P05LogDown q11EdgeS003G035082P05LogUp q11EdgeS003G035082P05LogY q11EdgeS003G035082P05LogH0 q11EdgeS003G035082P05LogP6 q11EdgeS003G035082P05LogPositive
    q11EdgeS003G035082P05LogDown_exact q11EdgeS003G035082P05LogUp_exact q11EdgeS003G035082P05LogY_exact q11EdgeS003G035082P05LogH0_exact q11EdgeS003G035082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P05LogDown = N3.frac (1224427427573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P05LogUp = N3.frac (612213713787) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082P05LogY = N3.frac (124915799797) (2323939055349) := rfl
  have hBridge7 : q11EdgeS003G035082P05LogH0 = N3.frac (590208700715544196397984658073352048170525137377279290626480835410940649804418963664934610164229978652593987964364231772266084) (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795) := rfl
  have hBridge8 : q11EdgeS003G035082P05LogP6 = N3.frac (14434723709664613274509264355060670162911593950853763275129887996348215983146994401745379414631013065334029626426352173116520843844241) (24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1224427427573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224427427572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2323939055349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2323939055348 rfl
  have hInt15 : (0 : Int) * 2323939055349 ≤ (124915799797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124915799797 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G035082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124915799797 : Int) * (590208700715544196397984658073352048170525137377279290626480835410940649804418963664934610164229978652593987964364231772266084 : Int) * (1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 : Int) = (73726391897030409483155900082168344189969218176976141524451658742850370434417886471079189152371193304033014415282349946452096645957184948 : Int) * 2323939055349 * 589639841737006628888843511672675293671911519402890071139493815072295552673903758942217652799156410439427144523595234628071795 := rfl
  have hBridge21 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0) = N3.frac (73726391897030409483155900082168344189969218176976141524451658742850370434417886471079189152371193304033014415282349946452096645957184948) (1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (73726391897030409483155900082168344189969218176976141524451658742850370434417886471079189152371193304033014415282349946452096645957184948 : Int) * (1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 : Int) = (147452783794060818966311800164336688379938436353952283048903317485700740868835772942158378304742386608066028830564699892904193291914369896 : Int) * 1 * 1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) = N3.frac (147452783794060818966311800164336688379938436353952283048903317485700740868835772942158378304742386608066028830564699892904193291914369896) (1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (57666228699463815683575016793848354312916487859768906666139997643299564423678348104336662667541076376546681888658045386822998074974816548692165684677582976164549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124915799797 : Int) * (14434723709664613274509264355060670162911593950853763275129887996348215983146994401745379414631013065334029626426352173116520843844241 : Int) * (57666228699463815683575016793848354312916487859768906666139997643299564423678348104336662667541076376546681888658045386822998074974816548692165684677582976164549 : Int) = (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077 : Int) * 2323939055349 * 24814002142927852699516337446171604764481484131245803562751008631721395297609291714180094907562979638382643384278639288890367636233936540838641670801 := rfl
  have hBridge31 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) = N3.frac (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077) (57666228699463815683575016793848354312916487859768906666139997643299564423678348104336662667541076376546681888658045386822998074974816548692165684677582976164549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2323939055349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (124915799797 : Int) * (124915799797 : Int) * (5400692732976402485511801 : Int) = (15603957038924185241209 : Int) * 2323939055349 * 2323939055349 := rfl
  have hBridge36 : (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) = N3.frac (15603957038924185241209) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G035082P05LogY ^ 2) = (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogY) := pow_two q11EdgeS003G035082P05LogY
  have hBridge38 : (q11EdgeS003G035082P05LogY ^ 2) = N3.frac (15603957038924185241209) (5400692732976402485511801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5400692732976402485511801 - (15603957038924185241209 : Int) * 1) * (5400692732976402485511801 : Int) = (5385088775937478300270592 : Int) * 1 * 5400692732976402485511801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2)) = N3.frac (5385088775937478300270592) (5400692732976402485511801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (57666228699463815683575016793848354312916487859768906666139997643299564423678348104336662667541076376546681888658045386822998074974816548692165684677582976164549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5400692732976402485511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57499616488824810254880736866307201306333469213853584373475934512599220022402813839203138673554631401657641671623463472965272721810964642819130761314623824068608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5385088775937478300270592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077 : Int) * 5400692732976402485511801 * (57499616488824810254880736866307201306333469213853584373475934512599220022402813839203138673554631401657641671623463472965272721810964642819130761314623824068608 : Int) = (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077 : Int) * 57666228699463815683575016793848354312916487859768906666139997643299564423678348104336662667541076376546681888658045386822998074974816548692165684677582976164549 * (5385088775937478300270592 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))) = N3.frac (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077) (57499616488824810254880736866307201306333469213853584373475934512599220022402813839203138673554631401657641671623463472965272721810964642819130761314623824068608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (57499616488824810254880736866307201306333469213853584373475934512599220022402813839203138673554631401657641671623463472965272721810964642819130761314623824068608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (28749808244412405127440368433153600653166734606926792186737967256299610011201406919601569336777315700828820835811731736482636360905482321409565380657311912034304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077 : Int) * (28749808244412405127440368433153600653166734606926792186737967256299610011201406919601569336777315700828820835811731736482636360905482321409565380657311912034304 : Int) = (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077 : Int) * 1 * 57499616488824810254880736866307201306333469213853584373475934512599220022402813839203138673554631401657641671623463472965272721810964642819130761314623824068608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2)))) = N3.frac (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077) (28749808244412405127440368433153600653166734606926792186737967256299610011201406919601569336777315700828820835811731736482636360905482321409565380657311912034304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G035082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G035082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G035082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((612213713787 : Int) * 1099511627776 - (1224427427573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G035082P05LogUp - q11EdgeS003G035082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1224427427573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1224427427573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1224427427573 : Int) = (1 : Int) * 1099511627776 * (1224427427573 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G035082P05LogUp - q11EdgeS003G035082P05LogDown) / q11EdgeS003G035082P05LogDown) = N3.frac (1) (1224427427573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (28749808244412405127440368433153600653166734606926792186737967256299610011201406919601569336777315700828820835811731736482636360905482321409565380657311912034304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((147452783794060818966311800164336688379938436353952283048903317485700740868835772942158378304742386608066028830564699892904193291914369896 : Int) * 28749808244412405127440368433153600653166734606926792186737967256299610011201406919601569336777315700828820835811731736482636360905482321409565380657311912034304 - (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077 : Int) * 1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455) * (1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720 : Int) = (170152785212171175043311007407908116956155828656581474673647059163913787729465314570763160214038470843832869986347497655954939519460427227503148610409373016000429 : Int) * 1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 * 28749808244412405127440368433153600653166734606926792186737967256299610011201406919601569336777315700828820835811731736482636360905482321409565380657311912034304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))))) = N3.frac (170152785212171175043311007407908116956155828656581474673647059163913787729465314570763160214038470843832869986347497655954939519460427227503148610409373016000429) (1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G035082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((170152785212171175043311007407908116956155828656581474673647059163913787729465314570763160214038470843832869986347497655954939519460427227503148610409373016000429 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720) * (150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 : Int) = (120752759376155405566625353198057521248537084535116796363013272766569151361193952125556335742143778288747831233987446873046531218846897939339031822814401493401088451954236331549 : Int) * 1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))))) + ((q11EdgeS003G035082P05LogK : Rat) * L2.lo)) = N3.frac (120752759376155405566625353198057521248537084535116796363013272766569151361193952125556335742143778288747831233987446873046531218846897939339031822814401493401088451954236331549) (150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (28749808244412405127440368433153600653166734606926792186737967256299610011201406919601569336777315700828820835811731736482636360905482321409565380657311912034304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (225891350491811754572745751974778290846310057625853367181512599870925507230868197225440901931821766220797877995663606500934999978543075382503727990878879308840960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((147452783794060818966311800164336688379938436353952283048903317485700740868835772942158378304742386608066028830564699892904193291914369896 : Int) * 28749808244412405127440368433153600653166734606926792186737967256299610011201406919601569336777315700828820835811731736482636360905482321409565380657311912034304 + (1803125057041473985814027869598506997858916044575004950500156118122867214848905478710705602327852680696556925745940908622039203282824708607419077 : Int) * 1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455) * (225891350491811754572745751974778290846310057625853367181512599870925507230868197225440901931821766220797877995663606500934999978543075382503727990878879308840960 : Int) = (24307540744595910483866754567149508071317354927478748450630280344922620392376901155165256227663018431635589435734624896745253081851482235973644245875331404585557 : Int) * 1370287056802433048434890004041684876871513213936263636464406664605138624821925772600317503521223614100700040228872408202799180629650781455 * 28749808244412405127440368433153600653166734606926792186737967256299610011201406919601569336777315700828820835811731736482636360905482321409565380657311912034304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))))) = N3.frac (24307540744595910483866754567149508071317354927478748450630280344922620392376901155165256227663018431635589435734624896745253081851482235973644245875331404585557) (225891350491811754572745751974778290846310057625853367181512599870925507230868197225440901931821766220797877995663606500934999978543075382503727990878879308840960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (225891350491811754572745751974778290846310057625853367181512599870925507230868197225440901931821766220797877995663606500934999978543075382503727990878879308840960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1224427427573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((24307540744595910483866754567149508071317354927478748450630280344922620392376901155165256227663018431635589435734624896745253081851482235973644245875331404585557 : Int) * 1224427427573 + (1 : Int) * 225891350491811754572745751974778290846310057625853367181512599870925507230868197225440901931821766220797877995663606500934999978543075382503727990878879308840960) * (1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720 : Int) = (170152785213462784717648905399808188291360385199145501692919980608096448644883467103590009963098404608778593353887931735170905445934152390513006617694191960979539 : Int) * 225891350491811754572745751974778290846310057625853367181512599870925507230868197225440901931821766220797877995663606500934999978543075382503727990878879308840960 * 1224427427573 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))))) + ((q11EdgeS003G035082P05LogUp - q11EdgeS003G035082P05LogDown) / q11EdgeS003G035082P05LogDown)) = N3.frac (170152785213462784717648905399808188291360385199145501692919980608096448644883467103590009963098404608778593353887931735170905445934152390513006617694191960979539) (1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G035082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((170152785213462784717648905399808188291360385199145501692919980608096448644883467103590009963098404608778593353887931735170905445934152390513006617694191960979539 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720) * (150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 : Int) = (120752759376278583064099941348591460001399421342976930016195978821977975755962546937179272782441859796003748752704562889697832705095235723964695866921325595483973821821194201571 : Int) * 1581239453442682282009220263823448035924170403380973570270588199096478550616077380578086313522752363545585145969645245506544999849801527677526095936152155161886720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))))) + ((q11EdgeS003G035082P05LogUp - q11EdgeS003G035082P05LogDown) / q11EdgeS003G035082P05LogDown)) + ((q11EdgeS003G035082P05LogK : Rat) * L2.hi)) = N3.frac (120752759376278583064099941348591460001399421342976930016195978821977975755962546937179272782441859796003748752704562889697832705095235723964695866921325595483973821821194201571) (150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (880438776823 : Int) * 150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 ≤ (120752759376155405566625353198057521248537084535116796363013272766569151361193952125556335742143778288747831233987446873046531218846897939339031822814401493401088451954236331549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48841784894948958326010505686410820347008194452471709416725965976253237989830003581102559686320631825277855677159043148293038017564742338875506858664892402358357160439813505024 rfl
  have hInt114 : (120752759376155405566625353198057521248537084535116796363013272766569151361193952125556335742143778288747831233987446873046531218846897939339031822814401493401088451954236331549 : Int) * 1099511627776 < ((880438776823 : Int)+1) * 150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101956960588705281520144686099730387912972045738127118924814198885090007575210334990263398863441365735755883982116512033834437706636605744384657014640633869641642839560186494975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))))) + ((q11EdgeS003G035082P05LogK : Rat) * L2.lo))) = N3.frac (880438776823) 1099511627776 := root129_rdn_cert (880438776823 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((880438776825 : Int)-1) * 150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 < (120752759376278583064099941348591460001399421342976930016195978821977975755962546937179272782441859796003748752704562889697832705095235723964695866921325595483973821821194201571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33478130164953265068627635592624934940483258609707459190274360561465692596513254525843907429436060277295294758397105700003519241412974216534522658999851223593025385542866436095 rfl
  have hInt118 : (120752759376278583064099941348591460001399421342976930016195978821977975755962546937179272782441859796003748752704562889697832705095235723964695866921325595483973821821194201571 : Int) * 1099511627776 ≤ (880438776825 : Int) * 150798745483654239846155191786141208259980240190598828341540164861343245565040338571365958549761997561033739659275555182127475724201348083260163873305526272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117320615318700974777527556193516273319496981580891369151265804299877552968527084045522051120325937283738444900878449482123956482788373866725641214305675048406974614457133563904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))))) + ((q11EdgeS003G035082P05LogUp - q11EdgeS003G035082P05LogDown) / q11EdgeS003G035082P05LogDown)) + ((q11EdgeS003G035082P05LogK : Rat) * L2.hi))) = N3.frac (880438776825) 1099511627776 := root129_rup_cert (880438776825 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G035082P05LogPositive.lo = N3.frac (880438776823) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G035082P05LogPositive.hi = N3.frac (880438776825) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (880438776823 : Int) * 1099511627776 = (880438776823 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))))) + ((q11EdgeS003G035082P05LogK : Rat) * L2.lo))) = q11EdgeS003G035082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (880438776825 : Int) * 1099511627776 = (880438776825 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P05LogY * q11EdgeS003G035082P05LogP6) / ((1 : Rat) - (q11EdgeS003G035082P05LogY ^ 2))))) + ((q11EdgeS003G035082P05LogUp - q11EdgeS003G035082P05LogDown) / q11EdgeS003G035082P05LogDown)) + ((q11EdgeS003G035082P05LogK : Rat) * L2.hi))) = q11EdgeS003G035082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G035082P05LogValue : QI := ⟨((880438776823 : Rat) / 1099511627776), ((880438776825 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082P05LogValue_exact : logI q11EdgeS003G035082P05LogArgument = q11EdgeS003G035082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082P05LogArgument q11EdgeS003G035082P05LogK q11EdgeS003G035082P05LogPositive q11EdgeS003G035082P05LogValue q11EdgeS003G035082P05LogK_exact q11EdgeS003G035082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P05LogArgument = N3.frac (15317433609794250116329396557782579749659769) (6877376307645033297218140850739457506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6877376307645033297218140850739457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6877376307645033297218140850739457506249999 rfl
  have hInt7 : (0 : Int) * 6877376307645033297218140850739457506250000 < (15317433609794250116329396557782579749659769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15317433609794250116329396557782579749659768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P05LogPositive.lo = N3.frac (880438776823) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G035082P05LogPositive.hi = N3.frac (880438776825) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G035082P05LogValue.lo = N3.frac (880438776823) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G035082P05LogValue.hi = N3.frac (880438776825) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (880438776823 : Int) * 1099511627776 = (880438776823 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G035082P05LogPositive.lo = q11EdgeS003G035082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (880438776825 : Int) * 1099511627776 = (880438776825 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G035082P05LogPositive.hi = q11EdgeS003G035082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082P05AtanMagnitude : Rat := ((284841415304415367049 : Rat) / 97473432075000000000)
def q11EdgeS003G035082P05AtanReduced : Rat := ((97473432075000000000 : Rat) / 284841415304415367049)
def q11EdgeS003G035082P05AtanRatio : Rat := ((105052312995584632951 : Rat) / 1236839093292661468196)
def q11EdgeS003G035082P05AtanDown : Rat := ((93388250977 : Rat) / 1099511627776)
def q11EdgeS003G035082P05AtanUp : Rat := ((46694125489 : Rat) / 549755813888)
def q11EdgeS003G035082P05AtanIndex : Nat := 1
theorem q11EdgeS003G035082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082P05AtanArgument = q11EdgeS003G035082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082P05AtanArgument = N3.frac (284841415304415367049) (97473432075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (97473432075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97473432074999999999 rfl
  have hInt5 : (0 : Int) * 97473432075000000000 ≤ (284841415304415367049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284841415304415367049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082P05AtanMagnitude = N3.frac (284841415304415367049) (97473432075000000000) := rfl
  have hInt8 : (97473432075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97473432075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (284841415304415367049 : Int) * 97473432075000000000 = (284841415304415367049 : Int) * 97473432075000000000 := rfl
  have hBridge11 : q11EdgeS003G035082P05AtanArgument = q11EdgeS003G035082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082P05AtanMagnitude = q11EdgeS003G035082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G035082P05AtanMagnitude = N3.frac (284841415304415367049) (97473432075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (97473432075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97473432074999999999 rfl
  have hInt5 : (1 : Int) * 97473432075000000000 < (284841415304415367049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187367983229415367048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (97473432075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 97473432075000000000 * (284841415304415367049 : Int) = (97473432075000000000 : Int) * 1 * (284841415304415367049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082P05AtanMagnitude) = N3.frac (97473432075000000000) (284841415304415367049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082P05AtanReduced = N3.frac (97473432075000000000) (284841415304415367049) := rfl
  have hInt14 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (97473432075000000000 : Int) * 284841415304415367049 = (97473432075000000000 : Int) * 284841415304415367049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082P05AtanMagnitude) = q11EdgeS003G035082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082P05AtanIndex_exact : atIdx q11EdgeS003G035082P05AtanReduced = q11EdgeS003G035082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G035082P05AtanReduced = N3.frac (97473432075000000000) (284841415304415367049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (284841415304415367049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284841415304415367048 rfl
  have hInt12 : (1 : Int) * 284841415304415367049 ≤ (97473432075000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494946041295584632951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (284841415304415367049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284841415304415367048 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (97473432075000000000 : Int) * 8 < (3 : Int) * 284841415304415367049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74736789313246101146 rfl
  have hBridge25 : q11EdgeS003G035082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G035082P05AtanIndex]
theorem q11EdgeS003G035082P05AtanRatio_exact : (q11EdgeS003G035082P05AtanReduced - (q11EdgeS003G035082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082P05AtanReduced * ((q11EdgeS003G035082P05AtanIndex : Rat) / 4)) = q11EdgeS003G035082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G035082P05AtanReduced = N3.frac (97473432075000000000) (284841415304415367049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G035082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G035082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1139365661217661468196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((97473432075000000000 : Int) * 4 - (1 : Int) * 284841415304415367049) * (1139365661217661468196 : Int) = (105052312995584632951 : Int) * 284841415304415367049 * 4 := rfl
  have hBridge16 : (q11EdgeS003G035082P05AtanReduced - ((q11EdgeS003G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (105052312995584632951) (1139365661217661468196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97473432075000000000 : Int) * (1 : Int) * (284841415304415367049 : Int) = (24368358018750000000 : Int) * 284841415304415367049 * 4 := rfl
  have hBridge22 : (q11EdgeS003G035082P05AtanReduced * ((q11EdgeS003G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (24368358018750000000) (284841415304415367049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 284841415304415367049 + (24368358018750000000 : Int) * 1) * (284841415304415367049 : Int) = (309209773323165367049 : Int) * 1 * 284841415304415367049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082P05AtanReduced * ((q11EdgeS003G035082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (309209773323165367049) (284841415304415367049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1139365661217661468196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (284841415304415367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1236839093292661468196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309209773323165367049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (105052312995584632951 : Int) * 284841415304415367049 * (1236839093292661468196 : Int) = (105052312995584632951 : Int) * 1139365661217661468196 * (309209773323165367049 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P05AtanReduced - ((q11EdgeS003G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P05AtanReduced * ((q11EdgeS003G035082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (105052312995584632951) (1236839093292661468196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082P05AtanRatio = N3.frac (105052312995584632951) (1236839093292661468196) := rfl
  have hInt35 : (1236839093292661468196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1236839093292661468196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (105052312995584632951 : Int) * 1236839093292661468196 = (105052312995584632951 : Int) * 1236839093292661468196 := rfl
  have hBridge38 : ((q11EdgeS003G035082P05AtanReduced - ((q11EdgeS003G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P05AtanReduced * ((q11EdgeS003G035082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082P05AtanDown_exact : rdn q11EdgeS003G035082P05AtanRatio = q11EdgeS003G035082P05AtanDown := by
  have hBridge1 : q11EdgeS003G035082P05AtanRatio = N3.frac (105052312995584632951) (1236839093292661468196) := rfl
  have hInt2 : 0 < (1236839093292661468196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (93388250977 : Int) * 1236839093292661468196 ≤ (105052312995584632951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 828911972540145019484 rfl
  have hInt4 : (105052312995584632951 : Int) * 1099511627776 < ((93388250977 : Int)+1) * 1236839093292661468196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407927120752516448711 rfl
  have hBridge5 : (rdn q11EdgeS003G035082P05AtanRatio) = N3.frac (93388250977) 1099511627776 := root129_rdn_cert (93388250977 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93388250977 : Int) * 1099511627776 = (93388250977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082P05AtanRatio) = q11EdgeS003G035082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082P05AtanUp_exact : rup q11EdgeS003G035082P05AtanRatio = q11EdgeS003G035082P05AtanUp := by
  have hBridge1 : q11EdgeS003G035082P05AtanRatio = N3.frac (105052312995584632951) (1236839093292661468196) := rfl
  have hInt2 : 0 < (1236839093292661468196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((93388250978 : Int)-1) * 1236839093292661468196 < (105052312995584632951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 828911972540145019483 rfl
  have hInt4 : (105052312995584632951 : Int) * 1099511627776 ≤ (93388250978 : Int) * 1236839093292661468196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 407927120752516448712 rfl
  have hBridge5 : (rup q11EdgeS003G035082P05AtanRatio) = N3.frac (93388250978) 1099511627776 := root129_rup_cert (93388250978 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P05AtanUp = N3.frac (46694125489) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93388250978 : Int) * 549755813888 = (46694125489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082P05AtanRatio) = q11EdgeS003G035082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082P05AtanH0 : Rat := ((1275153186743765682819572241669659832349901463444199386889457386095349747272990053473922377031268100755317905395366485218579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G035082P05AtanH1 : Rat := ((350920155466146008183695978986770361911162866083613226511558010453307581156112938274740808840662829 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G035082P05AtanH2 : Rat := ((174021542226542446368254395841462784637608944437439582879604138713968295059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G035082P05AtanH3 : Rat := ((143881605759674165797836946327157329252996483025599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G035082P05AtanH4 : Rat := ((13219691726976032648677175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G035082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P05AtanP1 : Rat := ((8721365420543141454529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082P05AtanP2 : Rat := ((76062214798645646599690448613987877774611841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082P05AtanP3 : Rat := ((663366369954832947068514486599730378784036172009614766949126477889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082P05AtanP4 : Rat := ((5785460520075308801502923305103946531721679955945815664822121964961225109326618217409281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082P05AtanP5 : Rat := ((50457115321702337419243047369112802292466082200870518222749799918338080771422166985820801762803366032444083649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082P05AtanP6 : Rat := ((440054940787052292108525255206669182815040790014954865070348853137210887854738081982163692963380152763354416695454888977978405896321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082P05AtanH6_exact : hsum (-q11EdgeS003G035082P05AtanDown ^ 2) 6 0 = q11EdgeS003G035082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge8 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (-8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082P05AtanH5_exact : hsum (-q11EdgeS003G035082P05AtanDown ^ 2) 5 1 = q11EdgeS003G035082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge8 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (-8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8721365420543141454529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH6)) = q11EdgeS003G035082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P05AtanDown ^ 2) 5 0 q11EdgeS003G035082P05AtanH6 q11EdgeS003G035082P05AtanH5 q11EdgeS003G035082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67bbe697e848452a : q11EdgeS003G035082P05AtanH4 = N3.frac (13219691726976032648677175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanH4_exact : hsum (-q11EdgeS003G035082P05AtanDown ^ 2) 4 2 = q11EdgeS003G035082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge8 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (-8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P05AtanH4 = N3.frac (13219691726976032648677175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67bbe697e848452a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8721365420543141454529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8721365420543141454529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH5) = N3.frac (-8721365420543141454529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8721365420543141454529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13219691726976032648677175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH5)) = N3.frac (13219691726976032648677175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13219691726976032648677175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13219691726976032648677175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH5)) = q11EdgeS003G035082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P05AtanDown ^ 2) 4 1 q11EdgeS003G035082P05AtanH5 q11EdgeS003G035082P05AtanH4 q11EdgeS003G035082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_71902248321b1204 : q11EdgeS003G035082P05AtanH3 = N3.frac (143881605759674165797836946327157329252996483025599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanH3_exact : hsum (-q11EdgeS003G035082P05AtanDown ^ 2) 3 3 = q11EdgeS003G035082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge8 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (-8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P05AtanH3 = N3.frac (143881605759674165797836946327157329252996483025599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71902248321b1204
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P05AtanH4 = N3.frac (13219691726976032648677175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67bbe697e848452a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8721365420543141454529 : Int) * (13219691726976032648677175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-115293762297889014903978873107812813277262675575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH4) = N3.frac (-115293762297889014903978873107812813277262675575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-115293762297889014903978873107812813277262675575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143881605759674165797836946327157329252996483025599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH4)) = N3.frac (143881605759674165797836946327157329252996483025599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143881605759674165797836946327157329252996483025599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143881605759674165797836946327157329252996483025599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH4)) = q11EdgeS003G035082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P05AtanDown ^ 2) 3 2 q11EdgeS003G035082P05AtanH4 q11EdgeS003G035082P05AtanH3 q11EdgeS003G035082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ee488be7a37b6785 : q11EdgeS003G035082P05AtanH2 = N3.frac (174021542226542446368254395841462784637608944437439582879604138713968295059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanH2_exact : hsum (-q11EdgeS003G035082P05AtanDown ^ 2) 2 4 = q11EdgeS003G035082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge8 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (-8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P05AtanH2 = N3.frac (174021542226542446368254395841462784637608944437439582879604138713968295059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee488be7a37b6785
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P05AtanH3 = N3.frac (143881605759674165797836946327157329252996483025599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71902248321b1204
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8721365420543141454529 : Int) * (143881605759674165797836946327157329252996483025599 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-179263437303520452098411346417229685862392270649338794886975042800212553 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH3) = N3.frac (-179263437303520452098411346417229685862392270649338794886975042800212553) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-179263437303520452098411346417229685862392270649338794886975042800212553 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174021542226542446368254395841462784637608944437439582879604138713968295059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH3)) = N3.frac (174021542226542446368254395841462784637608944437439582879604138713968295059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174021542226542446368254395841462784637608944437439582879604138713968295059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174021542226542446368254395841462784637608944437439582879604138713968295059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH3)) = q11EdgeS003G035082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P05AtanDown ^ 2) 2 3 q11EdgeS003G035082P05AtanH3 q11EdgeS003G035082P05AtanH2 q11EdgeS003G035082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4b9e103738bf0591 : q11EdgeS003G035082P05AtanH1 = N3.frac (350920155466146008183695978986770361911162866083613226511558010453307581156112938274740808840662829) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanH1_exact : hsum (-q11EdgeS003G035082P05AtanDown ^ 2) 1 5 = q11EdgeS003G035082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge8 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (-8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P05AtanH1 = N3.frac (350920155466146008183695978986770361911162866083613226511558010453307581156112938274740808840662829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b9e103738bf0591
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P05AtanH2 = N3.frac (174021542226542446368254395841462784637608944437439582879604138713968295059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee488be7a37b6785
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8721365420543141454529 : Int) * (174021542226542446368254395841462784637608944437439582879604138713968295059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1517705460804155411482602531205736998283380105234480529703854837358673597692752479047935503872211 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH2) = N3.frac (-1517705460804155411482602531205736998283380105234480529703854837358673597692752479047935503872211) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1517705460804155411482602531205736998283380105234480529703854837358673597692752479047935503872211 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350920155466146008183695978986770361911162866083613226511558010453307581156112938274740808840662829 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH2)) = N3.frac (350920155466146008183695978986770361911162866083613226511558010453307581156112938274740808840662829) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350920155466146008183695978986770361911162866083613226511558010453307581156112938274740808840662829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350920155466146008183695978986770361911162866083613226511558010453307581156112938274740808840662829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH2)) = q11EdgeS003G035082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P05AtanDown ^ 2) 1 4 q11EdgeS003G035082P05AtanH2 q11EdgeS003G035082P05AtanH1 q11EdgeS003G035082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b2b4fdc10518af47 : q11EdgeS003G035082P05AtanH0 = N3.frac (1275153186743765682819572241669659832349901463444199386889457386095349747272990053473922377031268100755317905395366485218579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanH0_exact : hsum (-q11EdgeS003G035082P05AtanDown ^ 2) 0 6 = q11EdgeS003G035082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge8 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (-8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P05AtanH0 = N3.frac (1275153186743765682819572241669659832349901463444199386889457386095349747272990053473922377031268100755317905395366485218579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2b4fdc10518af47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P05AtanH1 = N3.frac (350920155466146008183695978986770361911162866083613226511558010453307581156112938274740808840662829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b9e103738bf0591
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8721365420543141454529 : Int) * (350920155466146008183695978986770361911162866083613226511558010453307581156112938274740808840662829 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3060502909254069060107748471831045443302904006266251961718995392270825625346337867752072842400125805454164731143524002541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH1) = N3.frac (-3060502909254069060107748471831045443302904006266251961718995392270825625346337867752072842400125805454164731143524002541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3060502909254069060107748471831045443302904006266251961718995392270825625346337867752072842400125805454164731143524002541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275153186743765682819572241669659832349901463444199386889457386095349747272990053473922377031268100755317905395366485218579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH1)) = N3.frac (1275153186743765682819572241669659832349901463444199386889457386095349747272990053473922377031268100755317905395366485218579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275153186743765682819572241669659832349901463444199386889457386095349747272990053473922377031268100755317905395366485218579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275153186743765682819572241669659832349901463444199386889457386095349747272990053473922377031268100755317905395366485218579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P05AtanDown ^ 2)) * q11EdgeS003G035082P05AtanH1)) = q11EdgeS003G035082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P05AtanDown ^ 2) 0 5 q11EdgeS003G035082P05AtanH1 q11EdgeS003G035082P05AtanH0 q11EdgeS003G035082P05AtanH1_exact hBridge33
theorem q11EdgeS003G035082P05AtanP0_exact : (q11EdgeS003G035082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b072064936eea054 : q11EdgeS003G035082P05AtanP1 = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanP1_exact : (q11EdgeS003G035082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G035082P05AtanP1 = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b072064936eea054
  have hBridge2 : q11EdgeS003G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge10 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8721365420543141454529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P05AtanP0 * (q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8721365420543141454529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8721365420543141454529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P05AtanP0 * (q11EdgeS003G035082P05AtanDown ^ 2)) = q11EdgeS003G035082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05AtanDown ^ 2) 0 q11EdgeS003G035082P05AtanP0 q11EdgeS003G035082P05AtanP1 q11EdgeS003G035082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_46eb97d59e017d39 : q11EdgeS003G035082P05AtanP2 = N3.frac (76062214798645646599690448613987877774611841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanP2_exact : (q11EdgeS003G035082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G035082P05AtanP2 = N3.frac (76062214798645646599690448613987877774611841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_46eb97d59e017d39
  have hBridge2 : q11EdgeS003G035082P05AtanP1 = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b072064936eea054
  have hBridge3 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge10 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8721365420543141454529 : Int) * (8721365420543141454529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76062214798645646599690448613987877774611841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P05AtanP1 * (q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (76062214798645646599690448613987877774611841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76062214798645646599690448613987877774611841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76062214798645646599690448613987877774611841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P05AtanP1 * (q11EdgeS003G035082P05AtanDown ^ 2)) = q11EdgeS003G035082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05AtanDown ^ 2) 1 q11EdgeS003G035082P05AtanP1 q11EdgeS003G035082P05AtanP2 q11EdgeS003G035082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a30942cf601b45a8 : q11EdgeS003G035082P05AtanP3 = N3.frac (663366369954832947068514486599730378784036172009614766949126477889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanP3_exact : (q11EdgeS003G035082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G035082P05AtanP3 = N3.frac (663366369954832947068514486599730378784036172009614766949126477889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a30942cf601b45a8
  have hBridge2 : q11EdgeS003G035082P05AtanP2 = N3.frac (76062214798645646599690448613987877774611841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_46eb97d59e017d39
  have hBridge3 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge10 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76062214798645646599690448613987877774611841 : Int) * (8721365420543141454529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (663366369954832947068514486599730378784036172009614766949126477889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P05AtanP2 * (q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (663366369954832947068514486599730378784036172009614766949126477889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (663366369954832947068514486599730378784036172009614766949126477889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (663366369954832947068514486599730378784036172009614766949126477889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P05AtanP2 * (q11EdgeS003G035082P05AtanDown ^ 2)) = q11EdgeS003G035082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05AtanDown ^ 2) 2 q11EdgeS003G035082P05AtanP2 q11EdgeS003G035082P05AtanP3 q11EdgeS003G035082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed5becde58f4b7f7 : q11EdgeS003G035082P05AtanP4 = N3.frac (5785460520075308801502923305103946531721679955945815664822121964961225109326618217409281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanP4_exact : (q11EdgeS003G035082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G035082P05AtanP4 = N3.frac (5785460520075308801502923305103946531721679955945815664822121964961225109326618217409281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed5becde58f4b7f7
  have hBridge2 : q11EdgeS003G035082P05AtanP3 = N3.frac (663366369954832947068514486599730378784036172009614766949126477889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a30942cf601b45a8
  have hBridge3 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge10 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (663366369954832947068514486599730378784036172009614766949126477889 : Int) * (8721365420543141454529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5785460520075308801502923305103946531721679955945815664822121964961225109326618217409281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P05AtanP3 * (q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (5785460520075308801502923305103946531721679955945815664822121964961225109326618217409281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5785460520075308801502923305103946531721679955945815664822121964961225109326618217409281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5785460520075308801502923305103946531721679955945815664822121964961225109326618217409281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P05AtanP3 * (q11EdgeS003G035082P05AtanDown ^ 2)) = q11EdgeS003G035082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05AtanDown ^ 2) 3 q11EdgeS003G035082P05AtanP3 q11EdgeS003G035082P05AtanP4 q11EdgeS003G035082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab4ddc9399ed841b : q11EdgeS003G035082P05AtanP5 = N3.frac (50457115321702337419243047369112802292466082200870518222749799918338080771422166985820801762803366032444083649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanP5_exact : (q11EdgeS003G035082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G035082P05AtanP5 = N3.frac (50457115321702337419243047369112802292466082200870518222749799918338080771422166985820801762803366032444083649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab4ddc9399ed841b
  have hBridge2 : q11EdgeS003G035082P05AtanP4 = N3.frac (5785460520075308801502923305103946531721679955945815664822121964961225109326618217409281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed5becde58f4b7f7
  have hBridge3 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge10 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5785460520075308801502923305103946531721679955945815664822121964961225109326618217409281 : Int) * (8721365420543141454529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (50457115321702337419243047369112802292466082200870518222749799918338080771422166985820801762803366032444083649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P05AtanP4 * (q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (50457115321702337419243047369112802292466082200870518222749799918338080771422166985820801762803366032444083649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50457115321702337419243047369112802292466082200870518222749799918338080771422166985820801762803366032444083649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (50457115321702337419243047369112802292466082200870518222749799918338080771422166985820801762803366032444083649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P05AtanP4 * (q11EdgeS003G035082P05AtanDown ^ 2)) = q11EdgeS003G035082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05AtanDown ^ 2) 4 q11EdgeS003G035082P05AtanP4 q11EdgeS003G035082P05AtanP5 q11EdgeS003G035082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f3b572682dffbb61 : q11EdgeS003G035082P05AtanP6 = N3.frac (440054940787052292108525255206669182815040790014954865070348853137210887854738081982163692963380152763354416695454888977978405896321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanP6_exact : (q11EdgeS003G035082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G035082P05AtanP6 = N3.frac (440054940787052292108525255206669182815040790014954865070348853137210887854738081982163692963380152763354416695454888977978405896321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3b572682dffbb61
  have hBridge2 : q11EdgeS003G035082P05AtanP5 = N3.frac (50457115321702337419243047369112802292466082200870518222749799918338080771422166985820801762803366032444083649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab4ddc9399ed841b
  have hBridge3 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93388250977 : Int) * (93388250977 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8721365420543141454529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P05AtanDown ^ 2) = (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanDown) := pow_two q11EdgeS003G035082P05AtanDown
  have hBridge10 : (q11EdgeS003G035082P05AtanDown ^ 2) = N3.frac (8721365420543141454529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50457115321702337419243047369112802292466082200870518222749799918338080771422166985820801762803366032444083649 : Int) * (8721365420543141454529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (440054940787052292108525255206669182815040790014954865070348853137210887854738081982163692963380152763354416695454888977978405896321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P05AtanP5 * (q11EdgeS003G035082P05AtanDown ^ 2)) = N3.frac (440054940787052292108525255206669182815040790014954865070348853137210887854738081982163692963380152763354416695454888977978405896321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (440054940787052292108525255206669182815040790014954865070348853137210887854738081982163692963380152763354416695454888977978405896321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (440054940787052292108525255206669182815040790014954865070348853137210887854738081982163692963380152763354416695454888977978405896321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P05AtanP5 * (q11EdgeS003G035082P05AtanDown ^ 2)) = q11EdgeS003G035082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P05AtanDown ^ 2) 5 q11EdgeS003G035082P05AtanP5 q11EdgeS003G035082P05AtanP6 q11EdgeS003G035082P05AtanP5_exact hBridge19
def q11EdgeS003G035082P05AtanSeries : QI := ⟨((1871533510816497659704553189348881065689727662772478794621542942097605931316332198599323161055445179248597307357149830809926516281306468601652588321594189794289 : Rat) / (6435 * 2 ^ 520)), ((1871533510836626796627477950570055423395770725513643476769013756324301898091884610483198980549226911427360879892994076606623976913984262872360781119707233137679 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G035082P05AtanShifted : QI := ⟨((694512979357716960330029319849527609243477107343031210453770446196172279179248219881241712661035003013854834971677611659032944867974407094569879413967913437158076990728929057 : Rat) / (613689422607421875 * 2 ^ 520)), ((694512979359636624423723981387090440284999285457278861315567743710431439896736106714788807948257450301812240426647085102824941098718003514111912875623646540559634328685674719 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G035082P05AtanPositive : QI := ⟨((2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161 : Rat) / (613689422607421875 * 2 ^ 520)), ((2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G035082P05AtanValue : QI := ⟨((85286705723 : Rat) / 68719476736), ((682293645785 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ade6952025ce3079 : q11EdgeS003G035082P05AtanSeries.lo = N3.frac (1871533510816497659704553189348881065689727662772478794621542942097605931316332198599323161055445179248597307357149830809926516281306468601652588321594189794289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62e4c07374b2b7a6 : q11EdgeS003G035082P05AtanSeries.hi = N3.frac (1871533510836626796627477950570055423395770725513643476769013756324301898091884610483198980549226911427360879892994076606623976913984262872360781119707233137679) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanSeries_exact : atser q11EdgeS003G035082P05AtanRatio = q11EdgeS003G035082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082P05AtanRatio q11EdgeS003G035082P05AtanDown q11EdgeS003G035082P05AtanUp q11EdgeS003G035082P05AtanH0 q11EdgeS003G035082P05AtanP6 q11EdgeS003G035082P05AtanSeries
    q11EdgeS003G035082P05AtanDown_exact q11EdgeS003G035082P05AtanUp_exact q11EdgeS003G035082P05AtanH0_exact q11EdgeS003G035082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P05AtanDown = N3.frac (93388250977) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P05AtanUp = N3.frac (46694125489) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082P05AtanH0 = N3.frac (1275153186743765682819572241669659832349901463444199386889457386095349747272990053473922377031268100755317905395366485218579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2b4fdc10518af47
  have hBridge7 : q11EdgeS003G035082P05AtanP6 = N3.frac (440054940787052292108525255206669182815040790014954865070348853137210887854738081982163692963380152763354416695454888977978405896321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3b572682dffbb61
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (93388250977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93388250977 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G035082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (93388250977 : Int) * (1275153186743765682819572241669659832349901463444199386889457386095349747272990053473922377031268100755317905395366485218579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (119084325837748138977233989512828689949708341549346483177662169728018912250923516447047313670812485569911751816484427734487016355301683 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanH0) = N3.frac (119084325837748138977233989512828689949708341549346483177662169728018912250923516447047313670812485569911751816484427734487016355301683) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (93388250977 : Int) * (440054940787052292108525255206669182815040790014954865070348853137210887854738081982163692963380152763354416695454888977978405896321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (41095961253890113367454073054583397648942524668408960522516909457721964212755281118749904595961314576524742354756580147057118395932002188955617 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanP6) = N3.frac (41095961253890113367454073054583397648942524668408960522516909457721964212755281118749904595961314576524742354756580147057118395932002188955617) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (41095961253890113367454073054583397648942524668408960522516909457721964212755281118749904595961314576524742354756580147057118395932002188955617 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (41095961253890113367454073054583397648942524668408960522516909457721964212755281118749904595961314576524742354756580147057118395932002188955617 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanP6) / (13 : Rat)) = N3.frac (41095961253890113367454073054583397648942524668408960522516909457721964212755281118749904595961314576524742354756580147057118395932002188955617) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((119084325837748138977233989512828689949708341549346483177662169728018912250923516447047313670812485569911751816484427734487016355301683 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (41095961253890113367454073054583397648942524668408960522516909457721964212755281118749904595961314576524742354756580147057118395932002188955617 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1871533510816497659704553189348881065689727662772478794621542942097605931316332198599323161055445179248597307357149830809926516281306468601652588321594189794289 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanH0) - ((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanP6) / (13 : Rat))) = N3.frac (1871533510816497659704553189348881065689727662772478794621542942097605931316332198599323161055445179248597307357149830809926516281306468601652588321594189794289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((119084325837748138977233989512828689949708341549346483177662169728018912250923516447047313670812485569911751816484427734487016355301683 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (41095961253890113367454073054583397648942524668408960522516909457721964212755281118749904595961314576524742354756580147057118395932002188955617 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1871533510816538344706194540561114845222051700336151247720964666968523223056695343343893788783752741654147309058580590304857725295652055148864561003761255855119 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanH0) + ((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanP6) / (13 : Rat))) = N3.frac (1871533510816538344706194540561114845222051700336151247720964666968523223056695343343893788783752741654147309058580590304857725295652055148864561003761255855119) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46694125489 : Int) * 1099511627776 - (93388250977 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G035082P05AtanUp - q11EdgeS003G035082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1871533510816538344706194540561114845222051700336151247720964666968523223056695343343893788783752741654147309058580590304857725295652055148864561003761255855119 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1871533510836626796627477950570055423395770725513643476769013756324301898091884610483198980549226911427360879892994076606623976913984262872360781119707233137679 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanH0) + ((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P05AtanUp - q11EdgeS003G035082P05AtanDown)) = N3.frac (1871533510836626796627477950570055423395770725513643476769013756324301898091884610483198980549226911427360879892994076606623976913984262872360781119707233137679) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G035082P05AtanSeries.lo = N3.frac (1871533510816497659704553189348881065689727662772478794621542942097605931316332198599323161055445179248597307357149830809926516281306468601652588321594189794289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ade6952025ce3079
  have hBridge52 : q11EdgeS003G035082P05AtanSeries.hi = N3.frac (1871533510836626796627477950570055423395770725513643476769013756324301898091884610483198980549226911427360879892994076606623976913984262872360781119707233137679) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62e4c07374b2b7a6
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1871533510816497659704553189348881065689727662772478794621542942097605931316332198599323161055445179248597307357149830809926516281306468601652588321594189794289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1871533510816497659704553189348881065689727662772478794621542942097605931316332198599323161055445179248597307357149830809926516281306468601652588321594189794289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanH0) - ((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanP6) / (13 : Rat))) = q11EdgeS003G035082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1871533510836626796627477950570055423395770725513643476769013756324301898091884610483198980549226911427360879892994076606623976913984262872360781119707233137679 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1871533510836626796627477950570055423395770725513643476769013756324301898091884610483198980549226911427360879892994076606623976913984262872360781119707233137679 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanH0) + ((q11EdgeS003G035082P05AtanDown * q11EdgeS003G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P05AtanUp - q11EdgeS003G035082P05AtanDown)) = q11EdgeS003G035082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9859b67273af731f : q11EdgeS003G035082P05AtanShifted.lo = N3.frac (694512979357716960330029319849527609243477107343031210453770446196172279179248219881241712661035003013854834971677611659032944867974407094569879413967913437158076990728929057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b963720984990be3 : q11EdgeS003G035082P05AtanShifted.hi = N3.frac (694512979359636624423723981387090440284999285457278861315567743710431439896736106714788807948257450301812240426647085102824941098718003514111912875623646540559634328685674719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanShifted_exact : atanS q11EdgeS003G035082P05AtanReduced = q11EdgeS003G035082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082P05AtanReduced q11EdgeS003G035082P05AtanRatio q11EdgeS003G035082P05AtanIndex q11EdgeS003G035082P05AtanSeries q11EdgeS003G035082P05AtanShifted
    q11EdgeS003G035082P05AtanIndex_exact q11EdgeS003G035082P05AtanRatio_exact q11EdgeS003G035082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082P05AtanSeries.lo = N3.frac (1871533510816497659704553189348881065689727662772478794621542942097605931316332198599323161055445179248597307357149830809926516281306468601652588321594189794289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ade6952025ce3079
  have hBridge9 : q11EdgeS003G035082P05AtanSeries.hi = N3.frac (1871533510836626796627477950570055423395770725513643476769013756324301898091884610483198980549226911427360879892994076606623976913984262872360781119707233137679) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62e4c07374b2b7a6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1871533510816497659704553189348881065689727662772478794621542942097605931316332198599323161055445179248597307357149830809926516281306468601652588321594189794289 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (694512979357716960330029319849527609243477107343031210453770446196172279179248219881241712661035003013854834971677611659032944867974407094569879413967913437158076990728929057 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G035082P05AtanSeries.lo) = N3.frac (694512979357716960330029319849527609243477107343031210453770446196172279179248219881241712661035003013854834971677611659032944867974407094569879413967913437158076990728929057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1871533510836626796627477950570055423395770725513643476769013756324301898091884610483198980549226911427360879892994076606623976913984262872360781119707233137679 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (694512979359636624423723981387090440284999285457278861315567743710431439896736106714788807948257450301812240426647085102824941098718003514111912875623646540559634328685674719 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G035082P05AtanSeries.hi) = N3.frac (694512979359636624423723981387090440284999285457278861315567743710431439896736106714788807948257450301812240426647085102824941098718003514111912875623646540559634328685674719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082P05AtanShifted.lo = N3.frac (694512979357716960330029319849527609243477107343031210453770446196172279179248219881241712661035003013854834971677611659032944867974407094569879413967913437158076990728929057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9859b67273af731f
  have hBridge21 : q11EdgeS003G035082P05AtanShifted.hi = N3.frac (694512979359636624423723981387090440284999285457278861315567743710431439896736106714788807948257450301812240426647085102824941098718003514111912875623646540559634328685674719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b963720984990be3
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (694512979357716960330029319849527609243477107343031210453770446196172279179248219881241712661035003013854834971677611659032944867974407094569879413967913437158076990728929057 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (694512979357716960330029319849527609243477107343031210453770446196172279179248219881241712661035003013854834971677611659032944867974407094569879413967913437158076990728929057 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G035082P05AtanSeries.lo) = q11EdgeS003G035082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (694512979359636624423723981387090440284999285457278861315567743710431439896736106714788807948257450301812240426647085102824941098718003514111912875623646540559634328685674719 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (694512979359636624423723981387090440284999285457278861315567743710431439896736106714788807948257450301812240426647085102824941098718003514111912875623646540559634328685674719 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G035082P05AtanSeries.hi) = q11EdgeS003G035082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e2851fc4dedd7b21 : q11EdgeS003G035082P05AtanPositive.lo = N3.frac (2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c80635ea4143a7dd : q11EdgeS003G035082P05AtanPositive.hi = N3.frac (2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P05AtanPositive_exact : atanP q11EdgeS003G035082P05AtanMagnitude = q11EdgeS003G035082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082P05AtanMagnitude q11EdgeS003G035082P05AtanReduced q11EdgeS003G035082P05AtanShifted q11EdgeS003G035082P05AtanPositive
    q11EdgeS003G035082P05AtanReduced_exact q11EdgeS003G035082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P05AtanMagnitude = N3.frac (284841415304415367049) (97473432075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97473432075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97473432074999999999 rfl
  have hInt7 : (1 : Int) * 97473432075000000000 < (284841415304415367049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187367983229415367048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082P05AtanShifted.lo = N3.frac (694512979357716960330029319849527609243477107343031210453770446196172279179248219881241712661035003013854834971677611659032944867974407094569879413967913437158076990728929057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9859b67273af731f
  have hBridge24 : q11EdgeS003G035082P05AtanShifted.hi = N3.frac (694512979359636624423723981387090440284999285457278861315567743710431439896736106714788807948257450301812240426647085102824941098718003514111912875623646540559634328685674719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b963720984990be3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (694512979359636624423723981387090440284999285457278861315567743710431439896736106714788807948257450301812240426647085102824941098718003514111912875623646540559634328685674719 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P05AtanShifted.hi) = N3.frac (2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (694512979357716960330029319849527609243477107343031210453770446196172279179248219881241712661035003013854834971677611659032944867974407094569879413967913437158076990728929057 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P05AtanShifted.lo) = N3.frac (2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082P05AtanPositive.lo = N3.frac (2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2851fc4dedd7b21
  have hBridge46 : q11EdgeS003G035082P05AtanPositive.hi = N3.frac (2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80635ea4143a7dd
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P05AtanShifted.hi) = q11EdgeS003G035082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P05AtanShifted.lo) = q11EdgeS003G035082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082P05AtanValue_exact : atanI q11EdgeS003G035082P05AtanArgument = q11EdgeS003G035082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082P05AtanArgument q11EdgeS003G035082P05AtanMagnitude q11EdgeS003G035082P05AtanPositive q11EdgeS003G035082P05AtanValue
    q11EdgeS003G035082P05AtanMagnitude_exact q11EdgeS003G035082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P05AtanArgument = N3.frac (284841415304415367049) (97473432075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97473432075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97473432074999999999 rfl
  have hInt7 : (0 : Int) * 97473432075000000000 ≤ (284841415304415367049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284841415304415367049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P05AtanPositive.lo = N3.frac (2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2851fc4dedd7b21
  have hBridge10 : q11EdgeS003G035082P05AtanPositive.hi = N3.frac (2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80635ea4143a7dd
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1364587291568 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 964932314697130468200277184891644331289642280654781670276398114915934418431131407314277312507626769458049299672310443420508871295433623818151670645983702410422456737842855936 rfl
  have hInt13 : (2614254588991862937000985822593680767847776830818710646954115445814228153558221272229297756008869314196284449001617642670064946824100867258331483121321345479938211347335184161 : Int) * 1099511627776 < ((1364587291568 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1141494541484036825153210385016915723161766875973930521756099880453927679555276668753106991904092555668546281563774462273922433291843626611665236857779753589577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G035082P05AtanPositive.lo) = N3.frac (1364587291568) 1099511627776 := root129_rdn_cert (1364587291568 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1364587291570 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 969198462537524367088064430676321898823387125395545663613881904352119686263438367105834057685521644309976399313464179322108544894361078093332275185382595716188161206206332927 rfl
  have hInt17 : (2614254588993782601105212618412149435356066446782501098088169789111630875235871649039694161786023801864578775978645712739489920961024888206345673105913464835488853222810747103 : Int) * 1099511627776 ≤ (1364587291570 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1137228393643642926265423139232238155628022031233166528418616091017742411722969708961550246726197680816619181922620726372322759692916172336484632318380860283811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G035082P05AtanPositive.hi) = N3.frac (1364587291570) 1099511627776 := root129_rup_cert (1364587291570 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082P05AtanValue.lo = N3.frac (85286705723) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G035082P05AtanValue.hi = N3.frac (682293645785) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1364587291568 : Int) * 68719476736 = (85286705723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082P05AtanPositive.lo) = q11EdgeS003G035082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1364587291570 : Int) * 549755813888 = (682293645785 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082P05AtanPositive.hi) = q11EdgeS003G035082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082P05 : EV := ⟨⟨((-271566135541 : Rat) / 1099511627776), ((-271566135537 : Rat) / 1099511627776)⟩, ⟨((880438776823 : Rat) / 2199023255552), ((880438776825 : Rat) / 2199023255552)⟩, ⟨((85286705723 : Rat) / 68719476736), ((682293645785 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G035082P05AtU_exact : edge q11EdgeS003G035082P05U q11EdgeS003G035082Y = q11EdgeS003G035082P05 := by
  refine q11Edge082_exact q11EdgeS003G035082P05U q11EdgeS003G035082Y q11EdgeS003G035082P05LogArgument q11EdgeS003G035082P05AtanArgument q11EdgeS003G035082P05LogValue q11EdgeS003G035082P05AtanValue q11EdgeS003G035082P05
    q11EdgeS003G035082P05LogArgument_exact q11EdgeS003G035082P05AtanArgument_exact q11EdgeS003G035082P05LogValue_exact q11EdgeS003G035082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P05U = N3.frac (3702938398957399771637) (2622475225363441502500) := rfl
  have hBridge5 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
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
  have hInt17 : 0 < (2622475225363441502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2622475225363441502499 rfl
  have hInt18 : (0 : Int) * 2622475225363441502500 ≤ (3702938398957399771637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3702938398957399771637 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082P05LogValue.lo = N3.frac (880438776823) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G035082P05LogValue.hi = N3.frac (880438776825) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (880438776823 : Int) * (2199023255552 : Int) = (880438776823 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.lo) = N3.frac (880438776823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (880438776825 : Int) * (2199023255552 : Int) = (880438776825 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.hi) = N3.frac (880438776825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082P05AtanValue.lo = N3.frac (85286705723) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G035082P05AtanValue.hi = N3.frac (682293645785) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((880438776823 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1318584478729 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1318584478729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3702938398957399771637 : Int) * (-1318584478729 : Int) * (5766884007683180015230260346880000 : Int) = (-4882637098554840814961237284009373 : Int) * 2622475225363441502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4882637098554840814961237284009373) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (563172266375310548362330112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (85286705723 : Int) * (563172266375310548362330112 : Int) = (337723259135898767024765625 : Int) * 1048990090145376601 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082P05AtanValue.lo) = N3.frac (337723259135898767024765625) (563172266375310548362330112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (563172266375310548362330112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4882637098554840814961237284009373 : Int) * 563172266375310548362330112 + (337723259135898767024765625 : Int) * 5766884007683180015230260346880000) * (5766884007683180015230260346880000 : Int) = (-1424350925003237440627637284009373 : Int) * 5766884007683180015230260346880000 * 563172266375310548362330112 := rfl
  have hBridge57 : ((q11EdgeS003G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P05AtanValue.lo)) = N3.frac (-1424350925003237440627637284009373) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((880438776825 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1318584478727 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1318584478727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3702938398957399771637 : Int) * (-1318584478727 : Int) * (5766884007683180015230260346880000 : Int) = (-4882637098547434938163322484466099 : Int) * 2622475225363441502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4882637098547434938163322484466099) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (682293645785 : Int) * (4505378131002484386898640896 : Int) = (2701786073091149994376171875 : Int) * 1048990090145376601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082P05AtanValue.hi) = N3.frac (2701786073091149994376171875) (4505378131002484386898640896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4882637098547434938163322484466099 : Int) * 4505378131002484386898640896 + (2701786073091149994376171875 : Int) * 5766884007683180015230260346880000) * (5766884007683180015230260346880000 : Int) = (-1424350924990762945361822484466099 : Int) * 5766884007683180015230260346880000 * 4505378131002484386898640896 := rfl
  have hBridge77 : ((q11EdgeS003G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P05AtanValue.hi)) = N3.frac (-1424350924990762945361822484466099) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5766884007683180015230260346880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-271566135541 : Int) * 5766884007683180015230260346880000 ≤ (-1424350925003237440627637284009373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5154852987601700451478433590935552 rfl
  have hInt80 : (-1424350925003237440627637284009373 : Int) * 1099511627776 < ((-271566135541 : Int)+1) * 5766884007683180015230260346880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612031020081479563751826755944447 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P05AtanValue.lo))) = N3.frac (-271566135541) 1099511627776 := root129_rdn_cert (-271566135541 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5766884007683180015230260346880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-271566135537 : Int)-1) * 5766884007683180015230260346880000 < (-1424350924990762945361822484466099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570053559952196458563989642674175 rfl
  have hInt84 : (-1424350924990762945361822484466099 : Int) * 1099511627776 ≤ (-271566135537 : Int) * 5766884007683180015230260346880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4196830447730983556666270704205824 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P05AtanValue.hi))) = N3.frac (-271566135537) 1099511627776 := root129_rup_cert (-271566135537 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082P05.g.lo = N3.frac (-271566135541) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-271566135541 : Int) * 1099511627776 = (-271566135541 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P05AtanValue.lo))) = q11EdgeS003G035082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082P05.g.hi = N3.frac (-271566135537) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-271566135537 : Int) * 1099511627776 = (-271566135537 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P05AtanValue.hi))) = q11EdgeS003G035082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082P05.l.lo = N3.frac (880438776823) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (880438776823 : Int) * 2199023255552 = (880438776823 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.lo) = q11EdgeS003G035082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082P05.l.hi = N3.frac (880438776825) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (880438776825 : Int) * 2199023255552 = (880438776825 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P05LogValue.hi) = q11EdgeS003G035082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082P05.a.lo = N3.frac (85286705723) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (85286705723 : Int) * 68719476736 = (85286705723 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G035082P05AtanValue.lo = q11EdgeS003G035082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082P05.a.hi = N3.frac (682293645785) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (682293645785 : Int) * 549755813888 = (682293645785 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G035082P05AtanValue.hi = q11EdgeS003G035082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082P05_exact : edge (q11EdgeS003G035082X - pinnedEdge 5) q11EdgeS003G035082Y = q11EdgeS003G035082P05 := by
  rw [q11EdgeS003G035082P05U_exact]
  exact q11EdgeS003G035082P05AtU_exact

end Li2Lean.P0.Q11Data
end
