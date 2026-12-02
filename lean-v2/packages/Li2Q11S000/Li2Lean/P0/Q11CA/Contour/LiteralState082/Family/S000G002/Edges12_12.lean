/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082F03U : Rat := ((7383015395353694056629 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082F03LogArgument : Rat := ((54508946454744059365149542092604678258843641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082F03AtanArgument : Rat := ((7383015395353694056629 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082F03U_exact : q11EdgeS000G002082X + frequencyEdge 3 = q11EdgeS000G002082F03U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 2 + (7 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (7383015395353694056629 : Int) * 1250004595902350605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G002082X + frequencyEdge 3) = N3.frac (7383015395353694056629) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082F03U = N3.frac (7383015395353694056629) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7383015395353694056629 : Int) * 1250004595902350605000 = (7383015395353694056629 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X + frequencyEdge 3) = q11EdgeS000G002082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082F03LogArgument_exact : q11EdgeS000G002082F03U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082F03LogArgument := by
  have hBridge1 : q11EdgeS000G002082F03U = N3.frac (7383015395353694056629) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7383015395353694056629 : Int) * (7383015395353694056629 : Int) * (1562511489776998830916296564343866025000000 : Int) = (54508916328029663355548917092604678258843641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082F03U * q11EdgeS000G002082F03U) = N3.frac (54508916328029663355548917092604678258843641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03U ^ 2) = (q11EdgeS000G002082F03U * q11EdgeS000G002082F03U) := pow_two q11EdgeS000G002082F03U
  have hBridge8 : (q11EdgeS000G002082F03U ^ 2) = N3.frac (54508916328029663355548917092604678258843641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54508916328029663355548917092604678258843641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (54508946454744059365149542092604678258843641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082F03U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (54508946454744059365149542092604678258843641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082F03LogArgument = N3.frac (54508946454744059365149542092604678258843641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54508946454744059365149542092604678258843641 : Int) * 1562511489776998830916296564343866025000000 = (54508946454744059365149542092604678258843641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082F03U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082F03AtanArgument_exact : q11EdgeS000G002082F03U / q11EdgeS000G002082Y = q11EdgeS000G002082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G002082F03U = N3.frac (7383015395353694056629) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7383015395353694056629 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (7383015395353694056629 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082F03U / q11EdgeS000G002082Y) = N3.frac (7383015395353694056629) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082F03AtanArgument = N3.frac (7383015395353694056629) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7383015395353694056629 : Int) * 5488780775000000000 = (7383015395353694056629 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082F03U / q11EdgeS000G002082Y) = q11EdgeS000G002082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082F03LogK : Int := 5
def q11EdgeS000G002082F03LogDown : Rat := ((1198655594633 : Rat) / 1099511627776)
def q11EdgeS000G002082F03LogUp : Rat := ((599327797317 : Rat) / 549755813888)
def q11EdgeS000G002082F03LogY : Rat := ((99143966857 : Rat) / 2298167222409)
theorem q11EdgeS000G002082F03LogK_exact : logRed q11EdgeS000G002082F03LogArgument = q11EdgeS000G002082F03LogK := by
  have hBridge1 : q11EdgeS000G002082F03LogArgument = N3.frac (54508946454744059365149542092604678258843641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-80431655257153036277285371570030782178039 : Int) * 54508946454744059365149542092604678258843641 + (2805896032357692599632481644772007138456701 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082F03LogArgument.num = (54508946454744059365149542092604678258843641 : Int) ∧ q11EdgeS000G002082F03LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (-80431655257153036277285371570030782178039) (2805896032357692599632481644772007138456701) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54508946454744059365149542092604678258843641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54508946454744059365149542092604678258843641 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54508946454744059365149542092604678258843641 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50000367672863962589321490059003712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54508946454744059365149542092604678258843641 : Int) * 1 * (50000367672863962589321490059003712800000000 : Int) = (54508946454744059365149542092604678258843641 : Int) * 1562511489776998830916296564343866025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082F03LogArgument / pow2z (5 : Int)) = N3.frac (54508946454744059365149542092604678258843641) (50000367672863962589321490059003712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50000367672863962589321490059003712800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000367672863962589321490059003712799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54508946454744059365149542092604678258843641 : Int) * 3 ≤ (4 : Int) * 50000367672863962589321490059003712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36474631327223672261837333958200816423469077 rfl
  have hBridge42 : (q11EdgeS000G002082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50000367672863962589321490059003712800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000367672863962589321490059003712799999999 rfl
  have hInt45 : (2 : Int) * 50000367672863962589321490059003712800000000 ≤ (54508946454744059365149542092604678258843641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63526104018504252916805646159806609176530923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G002082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G002082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54508946454744059365149542092604678258843641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G002082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G002082F03LogDown_exact : rdn (q11EdgeS000G002082F03LogArgument / pow2z q11EdgeS000G002082F03LogK) = q11EdgeS000G002082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F03LogArgument = N3.frac (54508946454744059365149542092604678258843641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000367672863962589321490059003712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54508946454744059365149542092604678258843641 : Int) * 1 * (50000367672863962589321490059003712800000000 : Int) = (54508946454744059365149542092604678258843641 : Int) * 1562511489776998830916296564343866025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F03LogArgument / pow2z q11EdgeS000G002082F03LogK) = N3.frac (54508946454744059365149542092604678258843641) (50000367672863962589321490059003712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000367672863962589321490059003712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198655594633 : Int) * 50000367672863962589321490059003712800000000 ≤ (54508946454744059365149542092604678258843641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25081534421733149220105502215175780976572416 rfl
  have hInt18 : (54508946454744059365149542092604678258843641 : Int) * 1099511627776 < ((1198655594633 : Int)+1) * 50000367672863962589321490059003712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24918833251130813369215987843827931823427583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082F03LogArgument / pow2z q11EdgeS000G002082F03LogK)) = N3.frac (1198655594633) 1099511627776 := root129_rdn_cert (1198655594633 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F03LogDown = N3.frac (1198655594633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198655594633 : Int) * 1099511627776 = (1198655594633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082F03LogArgument / pow2z q11EdgeS000G002082F03LogK)) = q11EdgeS000G002082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F03LogUp_exact : rup (q11EdgeS000G002082F03LogArgument / pow2z q11EdgeS000G002082F03LogK) = q11EdgeS000G002082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F03LogArgument = N3.frac (54508946454744059365149542092604678258843641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000367672863962589321490059003712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54508946454744059365149542092604678258843641 : Int) * 1 * (50000367672863962589321490059003712800000000 : Int) = (54508946454744059365149542092604678258843641 : Int) * 1562511489776998830916296564343866025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F03LogArgument / pow2z q11EdgeS000G002082F03LogK) = N3.frac (54508946454744059365149542092604678258843641) (50000367672863962589321490059003712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000367672863962589321490059003712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198655594634 : Int)-1) * 50000367672863962589321490059003712800000000 < (54508946454744059365149542092604678258843641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081534421733149220105502215175780976572415 rfl
  have hInt18 : (54508946454744059365149542092604678258843641 : Int) * 1099511627776 ≤ (1198655594634 : Int) * 50000367672863962589321490059003712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24918833251130813369215987843827931823427584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082F03LogArgument / pow2z q11EdgeS000G002082F03LogK)) = N3.frac (1198655594634) 1099511627776 := root129_rup_cert (1198655594634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F03LogUp = N3.frac (599327797317) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198655594634 : Int) * 549755813888 = (599327797317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082F03LogArgument / pow2z q11EdgeS000G002082F03LogK)) = q11EdgeS000G002082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F03LogY_exact : logCoordinate q11EdgeS000G002082F03LogDown = q11EdgeS000G002082F03LogY := by
  have hBridge1 : q11EdgeS000G002082F03LogDown = N3.frac (1198655594633) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198655594633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (99143966857 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082F03LogDown - (1 : Rat)) = N3.frac (99143966857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198655594633 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2298167222409 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082F03LogDown + (1 : Rat)) = N3.frac (2298167222409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99143966857 : Int) * 1099511627776 * (2298167222409 : Int) = (99143966857 : Int) * 1099511627776 * (2298167222409 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082F03LogDown - (1 : Rat)) / (q11EdgeS000G002082F03LogDown + (1 : Rat))) = N3.frac (99143966857) (2298167222409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082F03LogDown = ((q11EdgeS000G002082F03LogDown - (1 : Rat)) / (q11EdgeS000G002082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082F03LogDown = N3.frac (99143966857) (2298167222409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt23 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99143966857 : Int) * 2298167222409 = (99143966857 : Int) * 2298167222409 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082F03LogDown = q11EdgeS000G002082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082F03LogH0 : Rat := ((1583239552849475168558245292361180699893272465476487032557402297935367919990325381588446644224873893003339557230922259759335372 : Rat) / 1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385)
def q11EdgeS000G002082F03LogH1 : Rat := ((99971870478814409111028596118876496590479128212879989376568915103741774245125666314013822198758636363 : Rat) / 299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585)
def q11EdgeS000G002082F03LogH2 : Rat := ((11359475181257710302900587421702309076660142309245389148121761175607102619232 : Rat) / 56721863043807071855425139070838911774032028298419098259296022141865708060785)
def q11EdgeS000G002082F03LogH3 : Rat := ((307289939394842377650939270656922357767871926429335 : Rat) / 2147915688424080203145138318603658433454426491141997)
def q11EdgeS000G002082F03LogH4 : Rat := ((6465084904353706224391348 : Rat) / 58097298403706078789396091)
def q11EdgeS000G002082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F03LogP1 : Rat := ((9829526164141914458449 : Rat) / 5281572582155098071763281)
def q11EdgeS000G002082F03LogP2 : Rat := ((96619584611550458660768812432788872947485601 : Rat) / 27895008940572470170716082059787771863044499884961)
def q11EdgeS000G002082F03LogP3 : Rat := ((949724734907758726037942959534387285943769604157860049482140292849 : Rat) / 147329514399498887936169192391789381231252021554335320154015641926923917041)
def q11EdgeS000G002082F03LogP4 : Rat := ((9335344130508558195619323043056881915421507649735349515874722466906857883793108102331201 : Rat) / 778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521)
def q11EdgeS000G002082F03LogP5 : Rat := ((91762009382102523716472938850986836161709548637929350821654620739416679287193287715447634733343810464350767249 : Rat) / 4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401)
def q11EdgeS000G002082F03LogP6 : Rat := ((901977072095612586069154406999966639208506632468274017069972961732170523835816093713372263350643743661593305332494241190519480536801 : Rat) / 21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681)
theorem q11EdgeS000G002082F03LogH6_exact : hsum (q11EdgeS000G002082F03LogY ^ 2) 6 0 = q11EdgeS000G002082F03LogH6 := by
  have hBridge1 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt2 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge6 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge8 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082F03LogH5_exact : hsum (q11EdgeS000G002082F03LogY ^ 2) 5 1 = q11EdgeS000G002082F03LogH5 := by
  have hBridge1 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt2 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge6 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge8 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9829526164141914458449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5281572582155098071763281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH6)) = q11EdgeS000G002082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 5 0 q11EdgeS000G002082F03LogH6 q11EdgeS000G002082F03LogH5 q11EdgeS000G002082F03LogH6_exact hBridge32
theorem q11EdgeS000G002082F03LogH4_exact : hsum (q11EdgeS000G002082F03LogY ^ 2) 4 2 = q11EdgeS000G002082F03LogH4 := by
  have hBridge1 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt2 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge6 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge8 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F03LogH4 = N3.frac (6465084904353706224391348) (58097298403706078789396091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58097298403706078789396091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9829526164141914458449 : Int) * (1 : Int) * (58097298403706078789396091 : Int) = (9829526164141914458449 : Int) * 5281572582155098071763281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH5) = N3.frac (9829526164141914458449) (58097298403706078789396091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58097298403706078789396091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58097298403706078789396091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58097298403706078789396091 + (9829526164141914458449 : Int) * 9) * (58097298403706078789396091 : Int) = (6465084904353706224391348 : Int) * 9 * 58097298403706078789396091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH5)) = N3.frac (6465084904353706224391348) (58097298403706078789396091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58097298403706078789396091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58097298403706078789396091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6465084904353706224391348 : Int) * 58097298403706078789396091 = (6465084904353706224391348 : Int) * 58097298403706078789396091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH5)) = q11EdgeS000G002082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 4 1 q11EdgeS000G002082F03LogH5 q11EdgeS000G002082F03LogH4 q11EdgeS000G002082F03LogH5_exact hBridge32
theorem q11EdgeS000G002082F03LogH3_exact : hsum (q11EdgeS000G002082F03LogY ^ 2) 3 3 = q11EdgeS000G002082F03LogH3 := by
  have hBridge1 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt2 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge6 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge8 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F03LogH3 = N3.frac (307289939394842377650939270656922357767871926429335) (2147915688424080203145138318603658433454426491141997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F03LogH4 = N3.frac (6465084904353706224391348) (58097298403706078789396091) := rfl
  have hInt19 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58097298403706078789396091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306845098346297171877876902657665490493489498734571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9829526164141914458449 : Int) * (6465084904353706224391348 : Int) * (306845098346297171877876902657665490493489498734571 : Int) = (63548721220743681866052571322409610626061099252 : Int) * 5281572582155098071763281 * 58097298403706078789396091 := rfl
  have hBridge23 : ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH4) = N3.frac (63548721220743681866052571322409610626061099252) (306845098346297171877876902657665490493489498734571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306845098346297171877876902657665490493489498734571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2147915688424080203145138318603658433454426491141997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306845098346297171877876902657665490493489498734571 + (63548721220743681866052571322409610626061099252 : Int) * 7) * (2147915688424080203145138318603658433454426491141997 : Int) = (307289939394842377650939270656922357767871926429335 : Int) * 7 * 306845098346297171877876902657665490493489498734571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH4)) = N3.frac (307289939394842377650939270656922357767871926429335) (2147915688424080203145138318603658433454426491141997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2147915688424080203145138318603658433454426491141997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2147915688424080203145138318603658433454426491141997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307289939394842377650939270656922357767871926429335 : Int) * 2147915688424080203145138318603658433454426491141997 = (307289939394842377650939270656922357767871926429335 : Int) * 2147915688424080203145138318603658433454426491141997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH4)) = q11EdgeS000G002082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 3 2 q11EdgeS000G002082F03LogH4 q11EdgeS000G002082F03LogH3 q11EdgeS000G002082F03LogH4_exact hBridge32
theorem q11EdgeS000G002082F03LogH2_exact : hsum (q11EdgeS000G002082F03LogY ^ 2) 2 4 = q11EdgeS000G002082F03LogH2 := by
  have hBridge1 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt2 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge6 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge8 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F03LogH2 = N3.frac (11359475181257710302900587421702309076660142309245389148121761175607102619232) (56721863043807071855425139070838911774032028298419098259296022141865708060785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F03LogH3 = N3.frac (307289939394842377650939270656922357767871926429335) (2147915688424080203145138318603658433454426491141997) := rfl
  have hInt19 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2147915688424080203145138318603658433454426491141997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11344372608761414371085027814167782354806405659683819651859204428373141612157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9829526164141914458449 : Int) * (307289939394842377650939270656922357767871926429335 : Int) * (11344372608761414371085027814167782354806405659683819651859204428373141612157 : Int) = (3020514499259186363111921506905344370747329912313899252511349446792201415 : Int) * 5281572582155098071763281 * 2147915688424080203145138318603658433454426491141997 := rfl
  have hBridge23 : ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH3) = N3.frac (3020514499259186363111921506905344370747329912313899252511349446792201415) (11344372608761414371085027814167782354806405659683819651859204428373141612157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11344372608761414371085027814167782354806405659683819651859204428373141612157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56721863043807071855425139070838911774032028298419098259296022141865708060785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11344372608761414371085027814167782354806405659683819651859204428373141612157 + (3020514499259186363111921506905344370747329912313899252511349446792201415 : Int) * 5) * (56721863043807071855425139070838911774032028298419098259296022141865708060785 : Int) = (11359475181257710302900587421702309076660142309245389148121761175607102619232 : Int) * 5 * 11344372608761414371085027814167782354806405659683819651859204428373141612157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH3)) = N3.frac (11359475181257710302900587421702309076660142309245389148121761175607102619232) (56721863043807071855425139070838911774032028298419098259296022141865708060785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56721863043807071855425139070838911774032028298419098259296022141865708060785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56721863043807071855425139070838911774032028298419098259296022141865708060785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11359475181257710302900587421702309076660142309245389148121761175607102619232 : Int) * 56721863043807071855425139070838911774032028298419098259296022141865708060785 = (11359475181257710302900587421702309076660142309245389148121761175607102619232 : Int) * 56721863043807071855425139070838911774032028298419098259296022141865708060785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH3)) = q11EdgeS000G002082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 2 3 q11EdgeS000G002082F03LogH3 q11EdgeS000G002082F03LogH2 q11EdgeS000G002082F03LogH3_exact hBridge32
theorem q11EdgeS000G002082F03LogH1_exact : hsum (q11EdgeS000G002082F03LogY ^ 2) 1 5 = q11EdgeS000G002082F03LogH1 := by
  have hBridge1 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt2 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge6 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge8 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F03LogH1 = N3.frac (99971870478814409111028596118876496590479128212879989376568915103741774245125666314013822198758636363) (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F03LogH2 = N3.frac (11359475181257710302900587421702309076660142309245389148121761175607102619232) (56721863043807071855425139070838911774032028298419098259296022141865708060785) := rfl
  have hInt19 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56721863043807071855425139070838911774032028298419098259296022141865708060785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9829526164141914458449 : Int) * (11359475181257710302900587421702309076660142309245389148121761175607102619232 : Int) * (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 : Int) = (111658258505093379617706733224934013106080414946997973049264354620195374962722269143054278732291168 : Int) * 5281572582155098071763281 * 56721863043807071855425139070838911774032028298419098259296022141865708060785 := rfl
  have hBridge23 : ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH2) = N3.frac (111658258505093379617706733224934013106080414946997973049264354620195374962722269143054278732291168) (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 + (111658258505093379617706733224934013106080414946997973049264354620195374962722269143054278732291168 : Int) * 3) * (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 : Int) = (99971870478814409111028596118876496590479128212879989376568915103741774245125666314013822198758636363 : Int) * 3 * 299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH2)) = N3.frac (99971870478814409111028596118876496590479128212879989376568915103741774245125666314013822198758636363) (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99971870478814409111028596118876496590479128212879989376568915103741774245125666314013822198758636363 : Int) * 299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 = (99971870478814409111028596118876496590479128212879989376568915103741774245125666314013822198758636363 : Int) * 299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH2)) = q11EdgeS000G002082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 1 4 q11EdgeS000G002082F03LogH2 q11EdgeS000G002082F03LogH1 q11EdgeS000G002082F03LogH2_exact hBridge32
theorem q11EdgeS000G002082F03LogH0_exact : hsum (q11EdgeS000G002082F03LogY ^ 2) 0 6 = q11EdgeS000G002082F03LogH0 := by
  have hBridge1 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt2 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge6 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge8 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F03LogH0 = N3.frac (1583239552849475168558245292361180699893272465476487032557402297935367919990325381588446644224873893003339557230922259759335372) (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F03LogH1 = N3.frac (99971870478814409111028596118876496590479128212879989376568915103741774245125666314013822198758636363) (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585) := rfl
  have hInt19 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9829526164141914458449 : Int) * (99971870478814409111028596118876496590479128212879989376568915103741774245125666314013822198758636363 : Int) * (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 : Int) = (982676116549712895916190083699254932252334485304366657778794700440329194958919057047067729873245578007907707851516863980987 : Int) * 5281572582155098071763281 * 299580636660927947194232668156954687732119143393798974210558952247364736610488832134612303760079035585 := rfl
  have hBridge23 : ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH1) = N3.frac (982676116549712895916190083699254932252334485304366657778794700440329194958919057047067729873245578007907707851516863980987) (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 + (982676116549712895916190083699254932252334485304366657778794700440329194958919057047067729873245578007907707851516863980987 : Int) * 1) * (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 : Int) = (1583239552849475168558245292361180699893272465476487032557402297935367919990325381588446644224873893003339557230922259759335372 : Int) * 1 * 1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH1)) = N3.frac (1583239552849475168558245292361180699893272465476487032557402297935367919990325381588446644224873893003339557230922259759335372) (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1583239552849475168558245292361180699893272465476487032557402297935367919990325381588446644224873893003339557230922259759335372 : Int) * 1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 = (1583239552849475168558245292361180699893272465476487032557402297935367919990325381588446644224873893003339557230922259759335372 : Int) * 1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F03LogY ^ 2) * q11EdgeS000G002082F03LogH1)) = q11EdgeS000G002082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 0 5 q11EdgeS000G002082F03LogH1 q11EdgeS000G002082F03LogH0 q11EdgeS000G002082F03LogH1_exact hBridge32
theorem q11EdgeS000G002082F03LogP0_exact : (q11EdgeS000G002082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F03LogP0 := by
  have hBridge1 : q11EdgeS000G002082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082F03LogP1_exact : (q11EdgeS000G002082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F03LogP1 := by
  have hBridge1 : q11EdgeS000G002082F03LogP1 = N3.frac (9829526164141914458449) (5281572582155098071763281) := rfl
  have hBridge2 : q11EdgeS000G002082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt4 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge8 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge10 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9829526164141914458449 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 1 * 5281572582155098071763281 := rfl
  have hBridge15 : (q11EdgeS000G002082F03LogP0 * (q11EdgeS000G002082F03LogY ^ 2)) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9829526164141914458449 : Int) * 5281572582155098071763281 = (9829526164141914458449 : Int) * 5281572582155098071763281 := rfl
  have hBridge19 : (q11EdgeS000G002082F03LogP0 * (q11EdgeS000G002082F03LogY ^ 2)) = q11EdgeS000G002082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 0 q11EdgeS000G002082F03LogP0 q11EdgeS000G002082F03LogP1 q11EdgeS000G002082F03LogP0_exact hBridge19
theorem q11EdgeS000G002082F03LogP2_exact : (q11EdgeS000G002082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F03LogP2 := by
  have hBridge1 : q11EdgeS000G002082F03LogP2 = N3.frac (96619584611550458660768812432788872947485601) (27895008940572470170716082059787771863044499884961) := rfl
  have hBridge2 : q11EdgeS000G002082F03LogP1 = N3.frac (9829526164141914458449) (5281572582155098071763281) := rfl
  have hBridge3 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt4 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge8 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge10 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge9.trans hBridge8
  have hInt11 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27895008940572470170716082059787771863044499884961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9829526164141914458449 : Int) * (9829526164141914458449 : Int) * (27895008940572470170716082059787771863044499884961 : Int) = (96619584611550458660768812432788872947485601 : Int) * 5281572582155098071763281 * 5281572582155098071763281 := rfl
  have hBridge15 : (q11EdgeS000G002082F03LogP1 * (q11EdgeS000G002082F03LogY ^ 2)) = N3.frac (96619584611550458660768812432788872947485601) (27895008940572470170716082059787771863044499884961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27895008940572470170716082059787771863044499884961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27895008940572470170716082059787771863044499884961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96619584611550458660768812432788872947485601 : Int) * 27895008940572470170716082059787771863044499884961 = (96619584611550458660768812432788872947485601 : Int) * 27895008940572470170716082059787771863044499884961 := rfl
  have hBridge19 : (q11EdgeS000G002082F03LogP1 * (q11EdgeS000G002082F03LogY ^ 2)) = q11EdgeS000G002082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 1 q11EdgeS000G002082F03LogP1 q11EdgeS000G002082F03LogP2 q11EdgeS000G002082F03LogP1_exact hBridge19
theorem q11EdgeS000G002082F03LogP3_exact : (q11EdgeS000G002082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F03LogP3 := by
  have hBridge1 : q11EdgeS000G002082F03LogP3 = N3.frac (949724734907758726037942959534387285943769604157860049482140292849) (147329514399498887936169192391789381231252021554335320154015641926923917041) := rfl
  have hBridge2 : q11EdgeS000G002082F03LogP2 = N3.frac (96619584611550458660768812432788872947485601) (27895008940572470170716082059787771863044499884961) := rfl
  have hBridge3 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt4 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge8 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge10 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge9.trans hBridge8
  have hInt11 : (27895008940572470170716082059787771863044499884961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147329514399498887936169192391789381231252021554335320154015641926923917041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96619584611550458660768812432788872947485601 : Int) * (9829526164141914458449 : Int) * (147329514399498887936169192391789381231252021554335320154015641926923917041 : Int) = (949724734907758726037942959534387285943769604157860049482140292849 : Int) * 27895008940572470170716082059787771863044499884961 * 5281572582155098071763281 := rfl
  have hBridge15 : (q11EdgeS000G002082F03LogP2 * (q11EdgeS000G002082F03LogY ^ 2)) = N3.frac (949724734907758726037942959534387285943769604157860049482140292849) (147329514399498887936169192391789381231252021554335320154015641926923917041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147329514399498887936169192391789381231252021554335320154015641926923917041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147329514399498887936169192391789381231252021554335320154015641926923917041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (949724734907758726037942959534387285943769604157860049482140292849 : Int) * 147329514399498887936169192391789381231252021554335320154015641926923917041 = (949724734907758726037942959534387285943769604157860049482140292849 : Int) * 147329514399498887936169192391789381231252021554335320154015641926923917041 := rfl
  have hBridge19 : (q11EdgeS000G002082F03LogP2 * (q11EdgeS000G002082F03LogY ^ 2)) = q11EdgeS000G002082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 2 q11EdgeS000G002082F03LogP2 q11EdgeS000G002082F03LogP3 q11EdgeS000G002082F03LogP2_exact hBridge19
theorem q11EdgeS000G002082F03LogP4_exact : (q11EdgeS000G002082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F03LogP4 := by
  have hBridge1 : q11EdgeS000G002082F03LogP4 = N3.frac (9335344130508558195619323043056881915421507649735349515874722466906857883793108102331201) (778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521) := rfl
  have hBridge2 : q11EdgeS000G002082F03LogP3 = N3.frac (949724734907758726037942959534387285943769604157860049482140292849) (147329514399498887936169192391789381231252021554335320154015641926923917041) := rfl
  have hBridge3 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt4 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge8 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge10 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge9.trans hBridge8
  have hInt11 : (147329514399498887936169192391789381231252021554335320154015641926923917041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (949724734907758726037942959534387285943769604157860049482140292849 : Int) * (9829526164141914458449 : Int) * (778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521 : Int) = (9335344130508558195619323043056881915421507649735349515874722466906857883793108102331201 : Int) * 147329514399498887936169192391789381231252021554335320154015641926923917041 * 5281572582155098071763281 := rfl
  have hBridge15 : (q11EdgeS000G002082F03LogP3 * (q11EdgeS000G002082F03LogY ^ 2)) = N3.frac (9335344130508558195619323043056881915421507649735349515874722466906857883793108102331201) (778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9335344130508558195619323043056881915421507649735349515874722466906857883793108102331201 : Int) * 778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521 = (9335344130508558195619323043056881915421507649735349515874722466906857883793108102331201 : Int) * 778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521 := rfl
  have hBridge19 : (q11EdgeS000G002082F03LogP3 * (q11EdgeS000G002082F03LogY ^ 2)) = q11EdgeS000G002082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 3 q11EdgeS000G002082F03LogP3 q11EdgeS000G002082F03LogP4 q11EdgeS000G002082F03LogP3_exact hBridge19
theorem q11EdgeS000G002082F03LogP5_exact : (q11EdgeS000G002082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F03LogP5 := by
  have hBridge1 : q11EdgeS000G002082F03LogP5 = N3.frac (91762009382102523716472938850986836161709548637929350821654620739416679287193287715447634733343810464350767249) (4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401) := rfl
  have hBridge2 : q11EdgeS000G002082F03LogP4 = N3.frac (9335344130508558195619323043056881915421507649735349515874722466906857883793108102331201) (778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521) := rfl
  have hBridge3 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt4 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge8 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge10 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge9.trans hBridge8
  have hInt11 : (778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9335344130508558195619323043056881915421507649735349515874722466906857883793108102331201 : Int) * (9829526164141914458449 : Int) * (4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401 : Int) = (91762009382102523716472938850986836161709548637929350821654620739416679287193287715447634733343810464350767249 : Int) * 778131523794618044660344592615466721382127645178698634313140135707440874312958005544447542233971521 * 5281572582155098071763281 := rfl
  have hBridge15 : (q11EdgeS000G002082F03LogP4 * (q11EdgeS000G002082F03LogY ^ 2)) = N3.frac (91762009382102523716472938850986836161709548637929350821654620739416679287193287715447634733343810464350767249) (4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91762009382102523716472938850986836161709548637929350821654620739416679287193287715447634733343810464350767249 : Int) * 4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401 = (91762009382102523716472938850986836161709548637929350821654620739416679287193287715447634733343810464350767249 : Int) * 4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401 := rfl
  have hBridge19 : (q11EdgeS000G002082F03LogP4 * (q11EdgeS000G002082F03LogY ^ 2)) = q11EdgeS000G002082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 4 q11EdgeS000G002082F03LogP4 q11EdgeS000G002082F03LogP5 q11EdgeS000G002082F03LogP4_exact hBridge19
theorem q11EdgeS000G002082F03LogP6_exact : (q11EdgeS000G002082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F03LogP6 := by
  have hBridge1 : q11EdgeS000G002082F03LogP6 = N3.frac (901977072095612586069154406999966639208506632468274017069972961732170523835816093713372263350643743661593305332494241190519480536801) (21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681) := rfl
  have hBridge2 : q11EdgeS000G002082F03LogP5 = N3.frac (91762009382102523716472938850986836161709548637929350821654620739416679287193287715447634733343810464350767249) (4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401) := rfl
  have hBridge3 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hInt4 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge8 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge10 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge9.trans hBridge8
  have hInt11 : (4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91762009382102523716472938850986836161709548637929350821654620739416679287193287715447634733343810464350767249 : Int) * (9829526164141914458449 : Int) * (21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681 : Int) = (901977072095612586069154406999966639208506632468274017069972961732170523835816093713372263350643743661593305332494241190519480536801 : Int) * 4109758121384221962759296369551899857041610729847227703635385722688123612455497305276362536350651032273588700059924007520401 * 5281572582155098071763281 := rfl
  have hBridge15 : (q11EdgeS000G002082F03LogP5 * (q11EdgeS000G002082F03LogY ^ 2)) = N3.frac (901977072095612586069154406999966639208506632468274017069972961732170523835816093713372263350643743661593305332494241190519480536801) (21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (901977072095612586069154406999966639208506632468274017069972961732170523835816093713372263350643743661593305332494241190519480536801 : Int) * 21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681 = (901977072095612586069154406999966639208506632468274017069972961732170523835816093713372263350643743661593305332494241190519480536801 : Int) * 21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681 := rfl
  have hBridge19 : (q11EdgeS000G002082F03LogP5 * (q11EdgeS000G002082F03LogY ^ 2)) = q11EdgeS000G002082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03LogY ^ 2) 5 q11EdgeS000G002082F03LogP5 q11EdgeS000G002082F03LogP6 q11EdgeS000G002082F03LogP5_exact hBridge19
def q11EdgeS000G002082F03LogPositive : QI := ⟨((3905542693483 : Rat) / 1099511627776), ((3905542693485 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082F03LogPositive_exact : logPos q11EdgeS000G002082F03LogArgument q11EdgeS000G002082F03LogK = q11EdgeS000G002082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082F03LogArgument q11EdgeS000G002082F03LogK q11EdgeS000G002082F03LogDown q11EdgeS000G002082F03LogUp q11EdgeS000G002082F03LogY q11EdgeS000G002082F03LogH0 q11EdgeS000G002082F03LogP6 q11EdgeS000G002082F03LogPositive
    q11EdgeS000G002082F03LogDown_exact q11EdgeS000G002082F03LogUp_exact q11EdgeS000G002082F03LogY_exact q11EdgeS000G002082F03LogH0_exact q11EdgeS000G002082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F03LogDown = N3.frac (1198655594633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082F03LogUp = N3.frac (599327797317) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G002082F03LogY = N3.frac (99143966857) (2298167222409) := rfl
  have hBridge7 : q11EdgeS000G002082F03LogH0 = N3.frac (1583239552849475168558245292361180699893272465476487032557402297935367919990325381588446644224873893003339557230922259759335372) (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385) := rfl
  have hBridge8 : q11EdgeS000G002082F03LogP6 = N3.frac (901977072095612586069154406999966639208506632468274017069972961732170523835816093713372263350643743661593305332494241190519480536801) (21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198655594633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198655594632 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2298167222409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2298167222408 rfl
  have hInt15 : (0 : Int) * 2298167222409 ≤ (99143966857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99143966857 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G002082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99143966857 : Int) * (1583239552849475168558245292361180699893272465476487032557402297935367919990325381588446644224873893003339557230922259759335372 : Int) * (3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 : Int) = (156968649754399866021383159739933174583606668754471507068661373376519756587621847392850832109143767702927661252419611217123090917915765804 : Int) * 2298167222409 * 1582256876732925455662329102277481444961020130991182665899623503234927590795366462531399576495000647425331649523070742895354385 := rfl
  have hBridge21 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0) = N3.frac (156968649754399866021383159739933174583606668754471507068661373376519756587621847392850832109143767702927661252419611217123090917915765804) (3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (156968649754399866021383159739933174583606668754471507068661373376519756587621847392850832109143767702927661252419611217123090917915765804 : Int) * (3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 : Int) = (313937299508799732042766319479866349167213337508943014137322746753039513175243694785701664218287535405855322504839222434246181835831531608 : Int) * 1 * 3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) = N3.frac (313937299508799732042766319479866349167213337508943014137322746753039513175243694785701664218287535405855322504839222434246181835831531608) (3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49883985125952962896688110415989232402745245857952025430479453836476001516231834993251310676984593482253427018085778635241827252959808312330865615015896098215529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99143966857 : Int) * (901977072095612586069154406999966639208506632468274017069972961732170523835816093713372263350643743661593305332494241190519480536801 : Int) * (49883985125952962896688110415989232402745245857952025430479453836476001516231834993251310676984593482253427018085778635241827252959808312330865615015896098215529 : Int) = (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457 : Int) * 2298167222409 * 21705985813192150165951901735945524939152372158338400153946259778963978830360138019423033189114283219859483828789570017314820581788824544630650195681 := rfl
  have hBridge31 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) = N3.frac (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457) (49883985125952962896688110415989232402745245857952025430479453836476001516231834993251310676984593482253427018085778635241827252959808312330865615015896098215529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2298167222409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (99143966857 : Int) * (99143966857 : Int) * (5281572582155098071763281 : Int) = (9829526164141914458449 : Int) * 2298167222409 * 2298167222409 := rfl
  have hBridge36 : (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) = N3.frac (9829526164141914458449) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G002082F03LogY ^ 2) = (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogY) := pow_two q11EdgeS000G002082F03LogY
  have hBridge38 : (q11EdgeS000G002082F03LogY ^ 2) = N3.frac (9829526164141914458449) (5281572582155098071763281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5281572582155098071763281 - (9829526164141914458449 : Int) * 1) * (5281572582155098071763281 : Int) = (5271743055990956157304832 : Int) * 1 * 5281572582155098071763281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2)) = N3.frac (5271743055990956157304832) (5281572582155098071763281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49883985125952962896688110415989232402745245857952025430479453836476001516231834993251310676984593482253427018085778635241827252959808312330865615015896098215529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5281572582155098071763281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49791146122163840758957233386442126712976259632646684302652169836337461348523932269926320842757734215049328139280490940579205074250119413109416462270066472255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5271743055990956157304832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457 : Int) * 5281572582155098071763281 * (49791146122163840758957233386442126712976259632646684302652169836337461348523932269926320842757734215049328139280490940579205074250119413109416462270066472255488 : Int) = (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457 : Int) * 49883985125952962896688110415989232402745245857952025430479453836476001516231834993251310676984593482253427018085778635241827252959808312330865615015896098215529 * (5271743055990956157304832 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))) = N3.frac (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457) (49791146122163840758957233386442126712976259632646684302652169836337461348523932269926320842757734215049328139280490940579205074250119413109416462270066472255488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49791146122163840758957233386442126712976259632646684302652169836337461348523932269926320842757734215049328139280490940579205074250119413109416462270066472255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24895573061081920379478616693221063356488129816323342151326084918168730674261966134963160421378867107524664069640245470289602537125059706554708231135033236127744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457 : Int) * (24895573061081920379478616693221063356488129816323342151326084918168730674261966134963160421378867107524664069640245470289602537125059706554708231135033236127744 : Int) = (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457 : Int) * 1 * 49791146122163840758957233386442126712976259632646684302652169836337461348523932269926320842757734215049328139280490940579205074250119413109416462270066472255488 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2)))) = N3.frac (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457) (24895573061081920379478616693221063356488129816323342151326084918168730674261966134963160421378867107524664069640245470289602537125059706554708231135033236127744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G002082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G002082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G002082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G002082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((599327797317 : Int) * 1099511627776 - (1198655594633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G002082F03LogUp - q11EdgeS000G002082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198655594633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198655594633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198655594633 : Int) = (1 : Int) * 1099511627776 * (1198655594633 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G002082F03LogUp - q11EdgeS000G002082F03LogDown) / q11EdgeS000G002082F03LogDown) = N3.frac (1) (1198655594633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24895573061081920379478616693221063356488129816323342151326084918168730674261966134963160421378867107524664069640245470289602537125059706554708231135033236127744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (456418839453168540290441306042386161535615713299261272774311556833093395694802712474324607725279230304618841276737833621976046513959427953502984237475609329008640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((313937299508799732042766319479866349167213337508943014137322746753039513175243694785701664218287535405855322504839222434246181835831531608 : Int) * 24895573061081920379478616693221063356488129816323342151326084918168730674261966134963160421378867107524664069640245470289602537125059706554708231135033236127744 - (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457 : Int) * 3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465) * (456418839453168540290441306042386161535615713299261272774311556833093395694802712474324607725279230304618841276737833621976046513959427953502984237475609329008640 : Int) = (39404685207192093568583576373549546391382158754586910703673172093987851563486306434524611736747285711128643367909236338476671599096198564872063839735895834278523 : Int) * 3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 * 24895573061081920379478616693221063356488129816323342151326084918168730674261966134963160421378867107524664069640245470289602537125059706554708231135033236127744 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))))) = N3.frac (39404685207192093568583576373549546391382158754586910703673172093987851563486306434524611736747285711128643367909236338476671599096198564872063839735895834278523) (456418839453168540290441306042386161535615713299261272774311556833093395694802712474324607725279230304618841276737833621976046513959427953502984237475609329008640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G002082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (456418839453168540290441306042386161535615713299261272774311556833093395694802712474324607725279230304618841276737833621976046513959427953502984237475609329008640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8705498494208689504441095467422221403801264062867379622923117767965190805336050271498195795541367155163170648131138489188691072730244216032085118054878412800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((39404685207192093568583576373549546391382158754586910703673172093987851563486306434524611736747285711128643367909236338476671599096198564872063839735895834278523 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 456418839453168540290441306042386161535615713299261272774311556833093395694802712474324607725279230304618841276737833621976046513959427953502984237475609329008640) * (8705498494208689504441095467422221403801264062867379622923117767965190805336050271498195795541367155163170648131138489188691072730244216032085118054878412800000000000000000000 : Int) = (30922543407711460376940249718426535203656620400051890744821689775486289111637054841272293770975069854857582724100463531973666626011532879789311743635787552826489399371867626063 : Int) * 456418839453168540290441306042386161535615713299261272774311556833093395694802712474324607725279230304618841276737833621976046513959427953502984237475609329008640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))))) + ((q11EdgeS000G002082F03LogK : Rat) * L2.lo)) = N3.frac (30922543407711460376940249718426535203656620400051890744821689775486289111637054841272293770975069854857582724100463531973666626011532879789311743635787552826489399371867626063) (8705498494208689504441095467422221403801264062867379622923117767965190805336050271498195795541367155163170648131138489188691072730244216032085118054878412800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24895573061081920379478616693221063356488129816323342151326084918168730674261966134963160421378867107524664069640245470289602537125059706554708231135033236127744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((313937299508799732042766319479866349167213337508943014137322746753039513175243694785701664218287535405855322504839222434246181835831531608 : Int) * 24895573061081920379478616693221063356488129816323342151326084918168730674261966134963160421378867107524664069640245470289602537125059706554708231135033236127744 + (89425584941621313768352304437620181277793858281899239252379651567860443725850479304665785735339299091199410487697890413736227600953454912804457 : Int) * 3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465) * (1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920 : Int) = (118214055621576290542565072698993153692899964401980672668343927290879872452220591768222645053794580646622360991050609047365168444056541205601227624087727911325839 : Int) * 3636290891538846792956345554396686008354103443715139607360485587628267567532425498303058535660834561568131154210073758764228757525168413465 * 24895573061081920379478616693221063356488129816323342151326084918168730674261966134963160421378867107524664069640245470289602537125059706554708231135033236127744 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))))) = N3.frac (118214055621576290542565072698993153692899964401980672668343927290879872452220591768222645053794580646622360991050609047365168444056541205601227624087727911325839) (1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198655594633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((118214055621576290542565072698993153692899964401980672668343927290879872452220591768222645053794580646622360991050609047365168444056541205601227624087727911325839 : Int) * 1198655594633 + (1 : Int) * 1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920) * (1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920 : Int) = (118214055622718617433200192614096384764849404798170782443203447389892448743442004442613629387309050308423462463233584812077104408043935464854864175966996924584079 : Int) * 1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920 * 1198655594633 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))))) + ((q11EdgeS000G002082F03LogUp - q11EdgeS000G002082F03LogDown) / q11EdgeS000G002082F03LogDown)) = N3.frac (118214055622718617433200192614096384764849404798170782443203447389892448743442004442613629387309050308423462463233584812077104408043935464854864175966996924584079) (1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G002082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (26116495482626068513323286402266664211403792188602138868769353303895572416008150814494587386624101465489511944393415467566073218190732648096255354164635238400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((118214055622718617433200192614096384764849404798170782443203447389892448743442004442613629387309050308423462463233584812077104408043935464854864175966996924584079 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920) * (26116495482626068513323286402266664211403792188602138868769353303895572416008150814494587386624101465489511944393415467566073218190732648096255354164635238400000000000000000000 : Int) = (92767630223156169474904454029036877829579853191676474594145591612061776673759235784107717553931855413078767792727283697636400044162879417767751998685162280844486179903515898131 : Int) * 1369256518359505620871323918127158484606847139897783818322934670499280187084408137422973823175837690913856523830213500865928139541878283860508952712426827987025920 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))))) + ((q11EdgeS000G002082F03LogUp - q11EdgeS000G002082F03LogDown) / q11EdgeS000G002082F03LogDown)) + ((q11EdgeS000G002082F03LogK : Rat) * L2.hi)) = N3.frac (92767630223156169474904454029036877829579853191676474594145591612061776673759235784107717553931855413078767792727283697636400044162879417767751998685162280844486179903515898131) (26116495482626068513323286402266664211403792188602138868769353303895572416008150814494587386624101465489511944393415467566073218190732648096255354164635238400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8705498494208689504441095467422221403801264062867379622923117767965190805336050271498195795541367155163170648131138489188691072730244216032085118054878412800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905542693483 : Int) * 8705498494208689504441095467422221403801264062867379622923117767965190805336050271498195795541367155163170648131138489188691072730244216032085118054878412800000000000000000000 ≤ (30922543407711460376940249718426535203656620400051890744821689775486289111637054841272293770975069854857582724100463531973666626011532879789311743635787552826489399371867626063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2839946101192019847759923035096140488785050975982910589039413047619446338123997880527357505570158167823508127200606319031693047759644454927710560989005412570725473726012325888 rfl
  have hInt114 : (30922543407711460376940249718426535203656620400051890744821689775486289111637054841272293770975069854857582724100463531973666626011532879789311743635787552826489399371867626063 : Int) * 1099511627776 < ((3905542693483 : Int)+1) * 8705498494208689504441095467422221403801264062867379622923117767965190805336050271498195795541367155163170648131138489188691072730244216032085118054878412800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5865552393016669656681172432326080915016213086884469033883704720345744467212052390970838289971208987339662520930532170156998024970599761104374557065873000229274526273987674111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))))) + ((q11EdgeS000G002082F03LogK : Rat) * L2.lo))) = N3.frac (3905542693483) 1099511627776 := root129_rdn_cert (3905542693483 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (26116495482626068513323286402266664211403792188602138868769353303895572416008150814494587386624101465489511944393415467566073218190732648096255354164635238400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905542693485 : Int)-1) * 26116495482626068513323286402266664211403792188602138868769353303895572416008150814494587386624101465489511944393415467566073218190732648096255354164635238400000000000000000000 < (92767630223156169474904454029036877829579853191676474594145591612061776673759235784107717553931855413078767792727283697636400044162879417767751998685162280844486179903515898131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6359880490967915971599444904436971950312752997259482463447702557157550758784989352557702854892703627048395082877578036455824211843075596194325390921396994450743779510406086655 rfl
  have hInt118 : (92767630223156169474904454029036877829579853191676474594145591612061776673759235784107717553931855413078767792727283697636400044162879417767751998685162280844486179903515898131 : Int) * 1099511627776 ≤ (3905542693485 : Int) * 26116495482626068513323286402266664211403792188602138868769353303895572416008150814494587386624101465489511944393415467566073218190732648096255354164635238400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19756614991658152541723841497829692261091039191342656405321650746738021657223161461936884531731397838441116861515837431110249006347657051901929963243238243949256220489593913344 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))))) + ((q11EdgeS000G002082F03LogUp - q11EdgeS000G002082F03LogDown) / q11EdgeS000G002082F03LogDown)) + ((q11EdgeS000G002082F03LogK : Rat) * L2.hi))) = N3.frac (3905542693485) 1099511627776 := root129_rup_cert (3905542693485 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G002082F03LogPositive.lo = N3.frac (3905542693483) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G002082F03LogPositive.hi = N3.frac (3905542693485) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905542693483 : Int) * 1099511627776 = (3905542693483 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))))) + ((q11EdgeS000G002082F03LogK : Rat) * L2.lo))) = q11EdgeS000G002082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905542693485 : Int) * 1099511627776 = (3905542693485 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F03LogY * q11EdgeS000G002082F03LogP6) / ((1 : Rat) - (q11EdgeS000G002082F03LogY ^ 2))))) + ((q11EdgeS000G002082F03LogUp - q11EdgeS000G002082F03LogDown) / q11EdgeS000G002082F03LogDown)) + ((q11EdgeS000G002082F03LogK : Rat) * L2.hi))) = q11EdgeS000G002082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G002082F03LogValue : QI := ⟨((3905542693483 : Rat) / 1099511627776), ((3905542693485 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082F03LogValue_exact : logI q11EdgeS000G002082F03LogArgument = q11EdgeS000G002082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082F03LogArgument q11EdgeS000G002082F03LogK q11EdgeS000G002082F03LogPositive q11EdgeS000G002082F03LogValue q11EdgeS000G002082F03LogK_exact q11EdgeS000G002082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F03LogArgument = N3.frac (54508946454744059365149542092604678258843641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (54508946454744059365149542092604678258843641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54508946454744059365149542092604678258843640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F03LogPositive.lo = N3.frac (3905542693483) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G002082F03LogPositive.hi = N3.frac (3905542693485) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082F03LogValue.lo = N3.frac (3905542693483) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G002082F03LogValue.hi = N3.frac (3905542693485) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905542693483 : Int) * 1099511627776 = (3905542693483 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G002082F03LogPositive.lo = q11EdgeS000G002082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905542693485 : Int) * 1099511627776 = (3905542693485 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082F03LogPositive.hi = q11EdgeS000G002082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082F03AtanMagnitude : Rat := ((7383015395353694056629 : Rat) / 5488780775000000000)
def q11EdgeS000G002082F03AtanReduced : Rat := ((5488780775000000000 : Rat) / 7383015395353694056629)
def q11EdgeS000G002082F03AtanRatio : Rat := ((5488780775000000000 : Rat) / 7383015395353694056629)
def q11EdgeS000G002082F03AtanDown : Rat := ((817413747 : Rat) / 1099511627776)
def q11EdgeS000G002082F03AtanUp : Rat := ((204353437 : Rat) / 274877906944)
def q11EdgeS000G002082F03AtanIndex : Nat := 0
theorem q11EdgeS000G002082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082F03AtanArgument = q11EdgeS000G002082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082F03AtanArgument = N3.frac (7383015395353694056629) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (7383015395353694056629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383015395353694056629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082F03AtanMagnitude = N3.frac (7383015395353694056629) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7383015395353694056629 : Int) * 5488780775000000000 = (7383015395353694056629 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082F03AtanArgument = q11EdgeS000G002082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082F03AtanMagnitude = q11EdgeS000G002082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G002082F03AtanMagnitude = N3.frac (7383015395353694056629) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (7383015395353694056629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7377526614578694056628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (7383015395353694056629 : Int) = (5488780775000000000 : Int) * 1 * (7383015395353694056629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082F03AtanMagnitude) = N3.frac (5488780775000000000) (7383015395353694056629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082F03AtanReduced = N3.frac (5488780775000000000) (7383015395353694056629) := rfl
  have hInt14 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 7383015395353694056629 = (5488780775000000000 : Int) * 7383015395353694056629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082F03AtanMagnitude) = q11EdgeS000G002082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082F03AtanIndex_exact : atIdx q11EdgeS000G002082F03AtanReduced = q11EdgeS000G002082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G002082F03AtanReduced = N3.frac (5488780775000000000) (7383015395353694056629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7383015395353694056629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7383015395353694056628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 7383015395353694056629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7339105149153694056628 rfl
  have hBridge13 : q11EdgeS000G002082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082F03AtanIndex]
theorem q11EdgeS000G002082F03AtanRatio_exact : (q11EdgeS000G002082F03AtanReduced - (q11EdgeS000G002082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082F03AtanReduced * ((q11EdgeS000G002082F03AtanIndex : Rat) / 4)) = q11EdgeS000G002082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G002082F03AtanReduced = N3.frac (5488780775000000000) (7383015395353694056629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 7383015395353694056629) * (7383015395353694056629 : Int) = (5488780775000000000 : Int) * 7383015395353694056629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082F03AtanReduced - ((q11EdgeS000G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (7383015395353694056629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7383015395353694056629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082F03AtanReduced * ((q11EdgeS000G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082F03AtanReduced * ((q11EdgeS000G002082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (7383015395353694056629 : Int) = (5488780775000000000 : Int) * 7383015395353694056629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F03AtanReduced - ((q11EdgeS000G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F03AtanReduced * ((q11EdgeS000G002082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (7383015395353694056629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082F03AtanRatio = N3.frac (5488780775000000000) (7383015395353694056629) := rfl
  have hInt35 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7383015395353694056629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 7383015395353694056629 = (5488780775000000000 : Int) * 7383015395353694056629 := rfl
  have hBridge38 : ((q11EdgeS000G002082F03AtanReduced - ((q11EdgeS000G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F03AtanReduced * ((q11EdgeS000G002082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082F03AtanDown_exact : rdn q11EdgeS000G002082F03AtanRatio = q11EdgeS000G002082F03AtanDown := by
  have hBridge1 : q11EdgeS000G002082F03AtanRatio = N3.frac (5488780775000000000) (7383015395353694056629) := rfl
  have hInt2 : 0 < (7383015395353694056629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (817413747 : Int) * 7383015395353694056629 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5951115357279258921137 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((817413747 : Int)+1) * 7383015395353694056629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1431900038074435135491 rfl
  have hBridge5 : (rdn q11EdgeS000G002082F03AtanRatio) = N3.frac (817413747) 1099511627776 := root129_rdn_cert (817413747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (817413747 : Int) * 1099511627776 = (817413747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082F03AtanRatio) = q11EdgeS000G002082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082F03AtanUp_exact : rup q11EdgeS000G002082F03AtanRatio = q11EdgeS000G002082F03AtanUp := by
  have hBridge1 : q11EdgeS000G002082F03AtanRatio = N3.frac (5488780775000000000) (7383015395353694056629) := rfl
  have hInt2 : 0 < (7383015395353694056629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((817413748 : Int)-1) * 7383015395353694056629 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5951115357279258921136 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (817413748 : Int) * 7383015395353694056629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1431900038074435135492 rfl
  have hBridge5 : (rup q11EdgeS000G002082F03AtanRatio) = N3.frac (817413748) 1099511627776 := root129_rup_cert (817413748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F03AtanUp = N3.frac (204353437) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (817413748 : Int) * 274877906944 = (204353437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082F03AtanRatio) = q11EdgeS000G002082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082F03AtanH0 : Rat := ((994166019907178301727521792766797278633852382354588696923187507496570063878044115021725050804642076255384090072803298724997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G002082F03AtanH1 : Rat := ((822354736123582375912591371352012462005741186862940638208450588628192530533490766004770070060054921 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G002082F03AtanH2 : Rat := ((136047170279106606224504193476632364497252276317997101446436879543254123957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G002082F03AtanH3 : Rat := ((16076511099788654701606319388306326942057508437751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G002082F03AtanH4 : Rat := ((13298178002273816860547855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G002082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F03AtanP1 : Rat := ((668165233784580009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G002082F03AtanP2 : Rat := ((446444779638402458656819984522440081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G002082F03AtanP3 : Rat := ((298298880558998483762907809756082521817899772452940729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G002082F03AtanP4 : Rat := ((199312941266381730543758968884881114602282097804296623559701046235286561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G002082F03AtanP5 : Rat := ((133173977997544213308308177688264326817064265069725161597714864119283876744924259146959049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G002082F03AtanP6 : Rat := ((88982222142751643568826475236214885118743917774797896286883157365686233768557120270367840162382879987051441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G002082F03AtanH6_exact : hsum (-q11EdgeS000G002082F03AtanDown ^ 2) 6 0 = q11EdgeS000G002082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge8 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (-668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082F03AtanH5_exact : hsum (-q11EdgeS000G002082F03AtanDown ^ 2) 5 1 = q11EdgeS000G002082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge8 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (-668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-668165233784580009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH6)) = q11EdgeS000G002082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F03AtanDown ^ 2) 5 0 q11EdgeS000G002082F03AtanH6 q11EdgeS000G002082F03AtanH5 q11EdgeS000G002082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8f400f9279768f21 : q11EdgeS000G002082F03AtanH4 = N3.frac (13298178002273816860547855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanH4_exact : hsum (-q11EdgeS000G002082F03AtanDown ^ 2) 4 2 = q11EdgeS000G002082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge8 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (-668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F03AtanH4 = N3.frac (13298178002273816860547855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f400f9279768f21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-668165233784580009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-668165233784580009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH5) = N3.frac (-668165233784580009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-668165233784580009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298178002273816860547855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH5)) = N3.frac (13298178002273816860547855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298178002273816860547855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298178002273816860547855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH5)) = q11EdgeS000G002082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F03AtanDown ^ 2) 4 1 q11EdgeS000G002082F03AtanH5 q11EdgeS000G002082F03AtanH4 q11EdgeS000G002082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c99f90010709283 : q11EdgeS000G002082F03AtanH3 = N3.frac (16076511099788654701606319388306326942057508437751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanH3_exact : hsum (-q11EdgeS000G002082F03AtanDown ^ 2) 3 3 = q11EdgeS000G002082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge8 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (-668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F03AtanH3 = N3.frac (16076511099788654701606319388306326942057508437751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c99f90010709283
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F03AtanH4 = N3.frac (13298178002273816860547855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f400f9279768f21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-668165233784580009 : Int) * (13298178002273816860547855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-987264468199804887681653255182022535647855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH4) = N3.frac (-987264468199804887681653255182022535647855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-987264468199804887681653255182022535647855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076511099788654701606319388306326942057508437751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH4)) = N3.frac (16076511099788654701606319388306326942057508437751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076511099788654701606319388306326942057508437751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076511099788654701606319388306326942057508437751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH4)) = q11EdgeS000G002082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F03AtanDown ^ 2) 3 2 q11EdgeS000G002082F03AtanH4 q11EdgeS000G002082F03AtanH3 q11EdgeS000G002082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7100fb5188e4eb3 : q11EdgeS000G002082F03AtanH2 = N3.frac (136047170279106606224504193476632364497252276317997101446436879543254123957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanH2_exact : hsum (-q11EdgeS000G002082F03AtanDown ^ 2) 2 4 = q11EdgeS000G002082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge8 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (-668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F03AtanH2 = N3.frac (136047170279106606224504193476632364497252276317997101446436879543254123957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7100fb5188e4eb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F03AtanH3 = N3.frac (16076511099788654701606319388306326942057508437751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c99f90010709283
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-668165233784580009 : Int) * (16076511099788654701606319388306326942057508437751 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-10741765797430681942816114472244292796748285111665785359591255519759 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH3) = N3.frac (-10741765797430681942816114472244292796748285111665785359591255519759) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-10741765797430681942816114472244292796748285111665785359591255519759 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047170279106606224504193476632364497252276317997101446436879543254123957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH3)) = N3.frac (136047170279106606224504193476632364497252276317997101446436879543254123957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047170279106606224504193476632364497252276317997101446436879543254123957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047170279106606224504193476632364497252276317997101446436879543254123957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH3)) = q11EdgeS000G002082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F03AtanDown ^ 2) 2 3 q11EdgeS000G002082F03AtanH3 q11EdgeS000G002082F03AtanH2 q11EdgeS000G002082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba93dbb08bd4a514 : q11EdgeS000G002082F03AtanH1 = N3.frac (822354736123582375912591371352012462005741186862940638208450588628192530533490766004770070060054921) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanH1_exact : hsum (-q11EdgeS000G002082F03AtanDown ^ 2) 1 5 = q11EdgeS000G002082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge8 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (-668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F03AtanH1 = N3.frac (822354736123582375912591371352012462005741186862940638208450588628192530533490766004770070060054921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba93dbb08bd4a514
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F03AtanH2 = N3.frac (136047170279106606224504193476632364497252276317997101446436879543254123957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7100fb5188e4eb3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-668165233784580009 : Int) * (136047170279106606224504193476632364497252276317997101446436879543254123957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-90901989335269830661841088367372100018081456892740386810127787354630685281918023444470175613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH2) = N3.frac (-90901989335269830661841088367372100018081456892740386810127787354630685281918023444470175613) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-90901989335269830661841088367372100018081456892740386810127787354630685281918023444470175613 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354736123582375912591371352012462005741186862940638208450588628192530533490766004770070060054921 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH2)) = N3.frac (822354736123582375912591371352012462005741186862940638208450588628192530533490766004770070060054921) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354736123582375912591371352012462005741186862940638208450588628192530533490766004770070060054921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354736123582375912591371352012462005741186862940638208450588628192530533490766004770070060054921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH2)) = q11EdgeS000G002082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F03AtanDown ^ 2) 1 4 q11EdgeS000G002082F03AtanH2 q11EdgeS000G002082F03AtanH1 q11EdgeS000G002082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6cc740f1a9167004 : q11EdgeS000G002082F03AtanH0 = N3.frac (994166019907178301727521792766797278633852382354588696923187507496570063878044115021725050804642076255384090072803298724997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanH0_exact : hsum (-q11EdgeS000G002082F03AtanDown ^ 2) 0 6 = q11EdgeS000G002082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge8 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (-668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F03AtanH0 = N3.frac (994166019907178301727521792766797278633852382354588696923187507496570063878044115021725050804642076255384090072803298724997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cc740f1a9167004
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F03AtanH1 = N3.frac (822354736123582375912591371352012462005741186862940638208450588628192530533490766004770070060054921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba93dbb08bd4a514
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-668165233784580009 : Int) * (822354736123582375912591371352012462005741186862940638208450588628192530533490766004770070060054921 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-183156281505290007088454362292983084347884662355516616344771579270598439744910688410208210988847438631136704486224763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH1) = N3.frac (-183156281505290007088454362292983084347884662355516616344771579270598439744910688410208210988847438631136704486224763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-183156281505290007088454362292983084347884662355516616344771579270598439744910688410208210988847438631136704486224763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994166019907178301727521792766797278633852382354588696923187507496570063878044115021725050804642076255384090072803298724997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH1)) = N3.frac (994166019907178301727521792766797278633852382354588696923187507496570063878044115021725050804642076255384090072803298724997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994166019907178301727521792766797278633852382354588696923187507496570063878044115021725050804642076255384090072803298724997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994166019907178301727521792766797278633852382354588696923187507496570063878044115021725050804642076255384090072803298724997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F03AtanDown ^ 2)) * q11EdgeS000G002082F03AtanH1)) = q11EdgeS000G002082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F03AtanDown ^ 2) 0 5 q11EdgeS000G002082F03AtanH1 q11EdgeS000G002082F03AtanH0 q11EdgeS000G002082F03AtanH1_exact hBridge33
theorem q11EdgeS000G002082F03AtanP0_exact : (q11EdgeS000G002082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G002082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_020f52bc84030c31 : q11EdgeS000G002082F03AtanP1 = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanP1_exact : (q11EdgeS000G002082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G002082F03AtanP1 = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_020f52bc84030c31
  have hBridge2 : q11EdgeS000G002082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge10 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (668165233784580009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F03AtanP0 * (q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (668165233784580009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (668165233784580009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F03AtanP0 * (q11EdgeS000G002082F03AtanDown ^ 2)) = q11EdgeS000G002082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03AtanDown ^ 2) 0 q11EdgeS000G002082F03AtanP0 q11EdgeS000G002082F03AtanP1 q11EdgeS000G002082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_360242868f35e462 : q11EdgeS000G002082F03AtanP2 = N3.frac (446444779638402458656819984522440081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanP2_exact : (q11EdgeS000G002082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G002082F03AtanP2 = N3.frac (446444779638402458656819984522440081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_360242868f35e462
  have hBridge2 : q11EdgeS000G002082F03AtanP1 = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_020f52bc84030c31
  have hBridge3 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge10 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (668165233784580009 : Int) * (668165233784580009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (446444779638402458656819984522440081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F03AtanP1 * (q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (446444779638402458656819984522440081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446444779638402458656819984522440081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (446444779638402458656819984522440081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F03AtanP1 * (q11EdgeS000G002082F03AtanDown ^ 2)) = q11EdgeS000G002082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03AtanDown ^ 2) 1 q11EdgeS000G002082F03AtanP1 q11EdgeS000G002082F03AtanP2 q11EdgeS000G002082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a62a782d60381e6f : q11EdgeS000G002082F03AtanP3 = N3.frac (298298880558998483762907809756082521817899772452940729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanP3_exact : (q11EdgeS000G002082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G002082F03AtanP3 = N3.frac (298298880558998483762907809756082521817899772452940729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a62a782d60381e6f
  have hBridge2 : q11EdgeS000G002082F03AtanP2 = N3.frac (446444779638402458656819984522440081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_360242868f35e462
  have hBridge3 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge10 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446444779638402458656819984522440081 : Int) * (668165233784580009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (298298880558998483762907809756082521817899772452940729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F03AtanP2 * (q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (298298880558998483762907809756082521817899772452940729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298298880558998483762907809756082521817899772452940729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (298298880558998483762907809756082521817899772452940729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F03AtanP2 * (q11EdgeS000G002082F03AtanDown ^ 2)) = q11EdgeS000G002082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03AtanDown ^ 2) 2 q11EdgeS000G002082F03AtanP2 q11EdgeS000G002082F03AtanP3 q11EdgeS000G002082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff8604038d9acf4c : q11EdgeS000G002082F03AtanP4 = N3.frac (199312941266381730543758968884881114602282097804296623559701046235286561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanP4_exact : (q11EdgeS000G002082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G002082F03AtanP4 = N3.frac (199312941266381730543758968884881114602282097804296623559701046235286561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff8604038d9acf4c
  have hBridge2 : q11EdgeS000G002082F03AtanP3 = N3.frac (298298880558998483762907809756082521817899772452940729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a62a782d60381e6f
  have hBridge3 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge10 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298298880558998483762907809756082521817899772452940729 : Int) * (668165233784580009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (199312941266381730543758968884881114602282097804296623559701046235286561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F03AtanP3 * (q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (199312941266381730543758968884881114602282097804296623559701046235286561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199312941266381730543758968884881114602282097804296623559701046235286561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (199312941266381730543758968884881114602282097804296623559701046235286561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F03AtanP3 * (q11EdgeS000G002082F03AtanDown ^ 2)) = q11EdgeS000G002082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03AtanDown ^ 2) 3 q11EdgeS000G002082F03AtanP3 q11EdgeS000G002082F03AtanP4 q11EdgeS000G002082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5de1623159f7731a : q11EdgeS000G002082F03AtanP5 = N3.frac (133173977997544213308308177688264326817064265069725161597714864119283876744924259146959049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanP5_exact : (q11EdgeS000G002082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G002082F03AtanP5 = N3.frac (133173977997544213308308177688264326817064265069725161597714864119283876744924259146959049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5de1623159f7731a
  have hBridge2 : q11EdgeS000G002082F03AtanP4 = N3.frac (199312941266381730543758968884881114602282097804296623559701046235286561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff8604038d9acf4c
  have hBridge3 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge10 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199312941266381730543758968884881114602282097804296623559701046235286561 : Int) * (668165233784580009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (133173977997544213308308177688264326817064265069725161597714864119283876744924259146959049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F03AtanP4 * (q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (133173977997544213308308177688264326817064265069725161597714864119283876744924259146959049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133173977997544213308308177688264326817064265069725161597714864119283876744924259146959049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (133173977997544213308308177688264326817064265069725161597714864119283876744924259146959049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F03AtanP4 * (q11EdgeS000G002082F03AtanDown ^ 2)) = q11EdgeS000G002082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03AtanDown ^ 2) 4 q11EdgeS000G002082F03AtanP4 q11EdgeS000G002082F03AtanP5 q11EdgeS000G002082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02729a1e2b095fd2 : q11EdgeS000G002082F03AtanP6 = N3.frac (88982222142751643568826475236214885118743917774797896286883157365686233768557120270367840162382879987051441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanP6_exact : (q11EdgeS000G002082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G002082F03AtanP6 = N3.frac (88982222142751643568826475236214885118743917774797896286883157365686233768557120270367840162382879987051441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02729a1e2b095fd2
  have hBridge2 : q11EdgeS000G002082F03AtanP5 = N3.frac (133173977997544213308308177688264326817064265069725161597714864119283876744924259146959049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5de1623159f7731a
  have hBridge3 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (817413747 : Int) * (817413747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (668165233784580009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F03AtanDown ^ 2) = (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanDown) := pow_two q11EdgeS000G002082F03AtanDown
  have hBridge10 : (q11EdgeS000G002082F03AtanDown ^ 2) = N3.frac (668165233784580009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133173977997544213308308177688264326817064265069725161597714864119283876744924259146959049 : Int) * (668165233784580009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (88982222142751643568826475236214885118743917774797896286883157365686233768557120270367840162382879987051441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F03AtanP5 * (q11EdgeS000G002082F03AtanDown ^ 2)) = N3.frac (88982222142751643568826475236214885118743917774797896286883157365686233768557120270367840162382879987051441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88982222142751643568826475236214885118743917774797896286883157365686233768557120270367840162382879987051441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (88982222142751643568826475236214885118743917774797896286883157365686233768557120270367840162382879987051441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F03AtanP5 * (q11EdgeS000G002082F03AtanDown ^ 2)) = q11EdgeS000G002082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F03AtanDown ^ 2) 5 q11EdgeS000G002082F03AtanP5 q11EdgeS000G002082F03AtanP6 q11EdgeS000G002082F03AtanP5_exact hBridge19
def q11EdgeS000G002082F03AtanSeries : QI := ⟨((12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Rat) / (5005 * 2 ^ 520)), ((12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G002082F03AtanShifted : QI := ⟨((12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Rat) / (5005 * 2 ^ 520)), ((12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G002082F03AtanPositive : QI := ⟨((514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673 : Rat) / (95462799072265625 * 2 ^ 520)), ((514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G002082F03AtanValue : QI := ⟨((1726291412581 : Rat) / 1099511627776), ((1726291412583 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b7a114d2abb67125 : q11EdgeS000G002082F03AtanSeries.lo = N3.frac (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_920d6663cee238e6 : q11EdgeS000G002082F03AtanSeries.hi = N3.frac (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanSeries_exact : atser q11EdgeS000G002082F03AtanRatio = q11EdgeS000G002082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082F03AtanRatio q11EdgeS000G002082F03AtanDown q11EdgeS000G002082F03AtanUp q11EdgeS000G002082F03AtanH0 q11EdgeS000G002082F03AtanP6 q11EdgeS000G002082F03AtanSeries
    q11EdgeS000G002082F03AtanDown_exact q11EdgeS000G002082F03AtanUp_exact q11EdgeS000G002082F03AtanH0_exact q11EdgeS000G002082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F03AtanDown = N3.frac (817413747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082F03AtanUp = N3.frac (204353437) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G002082F03AtanH0 = N3.frac (994166019907178301727521792766797278633852382354588696923187507496570063878044115021725050804642076255384090072803298724997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cc740f1a9167004
  have hBridge7 : q11EdgeS000G002082F03AtanP6 = N3.frac (88982222142751643568826475236214885118743917774797896286883157365686233768557120270367840162382879987051441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02729a1e2b095fd2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (817413747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 817413747 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (817413747 : Int) * (994166019907178301727521792766797278633852382354588696923187507496570063878044115021725050804642076255384090072803298724997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (812644971472403207812190161649665260717500316905341029395830071686361925562581391091207260181987844545773237990595647204760120333759 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanH0) = N3.frac (812644971472403207812190161649665260717500316905341029395830071686361925562581391091207260181987844545773237990595647204760120333759) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (817413747 : Int) * (88982222142751643568826475236214885118743917774797896286883157365686233768557120270367840162382879987051441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (72735291618092989860002901515637119342087005761757450571578548613476233571074206463731029295430478378867029869559427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanP6) = N3.frac (72735291618092989860002901515637119342087005761757450571578548613476233571074206463731029295430478378867029869559427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (72735291618092989860002901515637119342087005761757450571578548613476233571074206463731029295430478378867029869559427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (72735291618092989860002901515637119342087005761757450571578548613476233571074206463731029295430478378867029869559427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanP6) / (13 : Rat)) = N3.frac (72735291618092989860002901515637119342087005761757450571578548613476233571074206463731029295430478378867029869559427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((812644971472403207812190161649665260717500316905341029395830071686361925562581391091207260181987844545773237990595647204760120333759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (72735291618092989860002901515637119342087005761757450571578548613476233571074206463731029295430478378867029869559427 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanH0) - ((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanP6) / (13 : Rat))) = N3.frac (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((812644971472403207812190161649665260717500316905341029395830071686361925562581391091207260181987844545773237990595647204760120333759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (72735291618092989860002901515637119342087005761757450571578548613476233571074206463731029295430478378867029869559427 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (12771557346508765896621222057860515283335125534628378613369864856259542932966321651944511810938517407926129618950977373098057804297258629744455362384202121987 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanH0) + ((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanP6) / (13 : Rat))) = N3.frac (12771557346508765896621222057860515283335125534628378613369864856259542932966321651944511810938517407926129618950977373098057804297258629744455362384202121987) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((204353437 : Int) * 1099511627776 - (817413747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G002082F03AtanUp - q11EdgeS000G002082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((12771557346508765896621222057860515283335125534628378613369864856259542932966321651944511810938517407926129618950977373098057804297258629744455362384202121987 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanH0) + ((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F03AtanUp - q11EdgeS000G002082F03AtanDown)) = N3.frac (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082F03AtanSeries.lo = N3.frac (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7a114d2abb67125
  have hBridge52 : q11EdgeS000G002082F03AtanSeries.hi = N3.frac (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_920d6663cee238e6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanH0) - ((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanP6) / (13 : Rat))) = q11EdgeS000G002082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanH0) + ((q11EdgeS000G002082F03AtanDown * q11EdgeS000G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F03AtanUp - q11EdgeS000G002082F03AtanDown)) = q11EdgeS000G002082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b038e6fedde8bc7 : q11EdgeS000G002082F03AtanShifted.lo = N3.frac (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55e38f63c60c96ae : q11EdgeS000G002082F03AtanShifted.hi = N3.frac (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanShifted_exact : atanS q11EdgeS000G002082F03AtanReduced = q11EdgeS000G002082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082F03AtanReduced q11EdgeS000G002082F03AtanRatio q11EdgeS000G002082F03AtanIndex q11EdgeS000G002082F03AtanSeries q11EdgeS000G002082F03AtanShifted
    q11EdgeS000G002082F03AtanIndex_exact q11EdgeS000G002082F03AtanRatio_exact q11EdgeS000G002082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F03AtanSeries.lo = N3.frac (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7a114d2abb67125
  have hBridge5 : q11EdgeS000G002082F03AtanSeries.hi = N3.frac (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_920d6663cee238e6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082F03AtanSeries.lo) = N3.frac (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082F03AtanSeries.hi) = N3.frac (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082F03AtanShifted.lo = N3.frac (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b038e6fedde8bc7
  have hBridge17 : q11EdgeS000G002082F03AtanShifted.hi = N3.frac (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55e38f63c60c96ae
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082F03AtanSeries.lo) = q11EdgeS000G002082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082F03AtanSeries.hi) = q11EdgeS000G002082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c0c164ed9d043d9e : q11EdgeS000G002082F03AtanPositive.lo = N3.frac (514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9cd9419eeff0ebd : q11EdgeS000G002082F03AtanPositive.hi = N3.frac (514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F03AtanPositive_exact : atanP q11EdgeS000G002082F03AtanMagnitude = q11EdgeS000G002082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082F03AtanMagnitude q11EdgeS000G002082F03AtanReduced q11EdgeS000G002082F03AtanShifted q11EdgeS000G002082F03AtanPositive
    q11EdgeS000G002082F03AtanReduced_exact q11EdgeS000G002082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F03AtanMagnitude = N3.frac (7383015395353694056629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (7383015395353694056629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7377526614578694056628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082F03AtanShifted.lo = N3.frac (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b038e6fedde8bc7
  have hBridge24 : q11EdgeS000G002082F03AtanShifted.hi = N3.frac (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55e38f63c60c96ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (12771557362133117390952763175925409418449922894900112317408045466309623515891307204737438739640649453758906934605911163360697951888975748019293230342184452867 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F03AtanShifted.hi) = N3.frac (514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (12771557346508765896621222057860515283279119360082447011177662622092502351072914657507958573998401925493752919101250234120984911739777161392727749384641363197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F03AtanShifted.lo) = N3.frac (514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082F03AtanPositive.lo = N3.frac (514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0c164ed9d043d9e
  have hBridge46 : q11EdgeS000G002082F03AtanPositive.hi = N3.frac (514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9cd9419eeff0ebd
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F03AtanShifted.hi) = q11EdgeS000G002082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F03AtanShifted.lo) = q11EdgeS000G002082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082F03AtanValue_exact : atanI q11EdgeS000G002082F03AtanArgument = q11EdgeS000G002082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082F03AtanArgument q11EdgeS000G002082F03AtanMagnitude q11EdgeS000G002082F03AtanPositive q11EdgeS000G002082F03AtanValue
    q11EdgeS000G002082F03AtanMagnitude_exact q11EdgeS000G002082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F03AtanArgument = N3.frac (7383015395353694056629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (7383015395353694056629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383015395353694056629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F03AtanPositive.lo = N3.frac (514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0c164ed9d043d9e
  have hBridge10 : q11EdgeS000G002082F03AtanPositive.hi = N3.frac (514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9cd9419eeff0ebd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726291412581 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134807849078844804919785019809801736404001117247340896274458364839162924416508058696025040037342506817891708747487158028865562559026678986783344650507155448901416527748661248 rfl
  have hInt13 : (514453579174386643795256679642449594792188687042576974683932664660419623987453790105214816100855519929761052094700696442440369535514067829987883692824897292722459224977593673 : Int) * 1099511627776 < ((1726291412581 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192858550771558996268535268842640938732884751561569889152819101107260068603599864247790296204480499312912048333681605079157084821216448857854840961189382151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G002082F03AtanPositive.lo) = N3.frac (1726291412581) 1099511627776 := root129_rdn_cert (1726291412581 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726291412583 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134807850880209888254880851488315889491081749052773435440424559636694678342253890936443153955226634142322157639915954354254402729526891385975810690165825727319828135344603135 rfl
  have hInt17 : (514453579174684654651507963704652985832873994302772203221250211353024837726846387619945051949242387813070391265524387067600455845641995663980194299892081695100061468954045111 : Int) * 1099511627776 ≤ (1726291412583 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 192858548970193912933439437164126785645804119756137349986852906309728314677854032007372182286596371988481599441252808753768244650716236458662374921530711872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G002082F03AtanPositive.hi) = N3.frac (1726291412583) 1099511627776 := root129_rup_cert (1726291412583 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082F03AtanValue.lo = N3.frac (1726291412581) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082F03AtanValue.hi = N3.frac (1726291412583) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726291412581 : Int) * 1099511627776 = (1726291412581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082F03AtanPositive.lo) = q11EdgeS000G002082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726291412583 : Int) * 1099511627776 = (1726291412583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082F03AtanPositive.hi) = q11EdgeS000G002082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082F03 : EV := ⟨⟨((1261816335947 : Rat) / 274877906944), ((5047265343795 : Rat) / 1099511627776)⟩, ⟨((3905542693483 : Rat) / 2199023255552), ((3905542693485 : Rat) / 2199023255552)⟩, ⟨((1726291412581 : Rat) / 1099511627776), ((1726291412583 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082F03AtU_exact : edge q11EdgeS000G002082F03U q11EdgeS000G002082Y = q11EdgeS000G002082F03 := by
  refine q11Edge082_exact q11EdgeS000G002082F03U q11EdgeS000G002082Y q11EdgeS000G002082F03LogArgument q11EdgeS000G002082F03AtanArgument q11EdgeS000G002082F03LogValue q11EdgeS000G002082F03AtanValue q11EdgeS000G002082F03
    q11EdgeS000G002082F03LogArgument_exact q11EdgeS000G002082F03AtanArgument_exact q11EdgeS000G002082F03LogValue_exact q11EdgeS000G002082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F03U = N3.frac (7383015395353694056629) (1250004595902350605000) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (1250004595902350605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250004595902350604999 rfl
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (7383015395353694056629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383015395353694056629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082F03LogValue.lo = N3.frac (3905542693483) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G002082F03LogValue.hi = N3.frac (3905542693485) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905542693483 : Int) * (2199023255552 : Int) = (3905542693483 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.lo) = N3.frac (3905542693483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905542693485 : Int) * (2199023255552 : Int) = (3905542693485 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.hi) = N3.frac (3905542693485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082F03AtanValue.lo = N3.frac (1726291412581) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082F03AtanValue.hi = N3.frac (1726291412583) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905542693483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706519437931 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706519437931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7383015395353694056629 : Int) * (1706519437931 : Int) * (2748789175936149226496416808960000 : Int) = (12599259282714905730463056364594599 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.lo) - (1 : Rat))) = N3.frac (12599259282714905730463056364594599) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1726291412581 : Int) * (4294983087400233166400651264 : Int) = (29610109741944331032109375 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082F03AtanValue.lo) = N3.frac (29610109741944331032109375) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12599259282714905730463056364594599 : Int) * 4294983087400233166400651264 + (29610109741944331032109375 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (12618209752949750102323606364594599 : Int) * 2748789175936149226496416808960000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F03AtanValue.lo)) = N3.frac (12618209752949750102323606364594599) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905542693485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706519437933 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706519437933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7383015395353694056629 : Int) * (1706519437933 : Int) * (2748789175936149226496416808960000 : Int) = (12599259282729671761253763752707857 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.hi) - (1 : Rat))) = N3.frac (12599259282729671761253763752707857) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1726291412583 : Int) * (4294983087400233166400651264 : Int) = (29610109741978635911953125 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082F03AtanValue.hi) = N3.frac (29610109741978635911953125) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12599259282729671761253763752707857 : Int) * 4294983087400233166400651264 + (29610109741978635911953125 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (12618209752964538088237413752707857 : Int) * 2748789175936149226496416808960000 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F03AtanValue.hi)) = N3.frac (12618209752964538088237413752707857) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5047265343788 : Int) * 2748789175936149226496416808960000 ≤ (12618209752949750102323606364594599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2677110128943529820444962087501824 rfl
  have hInt80 : (12618209752949750102323606364594599 : Int) * 1099511627776 < ((5047265343788 : Int)+1) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71679046992619406051454721458175 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F03AtanValue.lo))) = N3.frac (5047265343788) 1099511627776 := root129_rdn_cert (5047265343788 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5047265343795 : Int)-1) * 2748789175936149226496416808960000 < (12618209752964538088237413752707857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2443937536945554599609758260396031 rfl
  have hInt84 : (12618209752964538088237413752707857 : Int) * 1099511627776 ≤ (5047265343795 : Int) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304851638990594626886658548563968 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F03AtanValue.hi))) = N3.frac (5047265343795) 1099511627776 := root129_rup_cert (5047265343795 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082F03.g.lo = N3.frac (1261816335947) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5047265343788 : Int) * 274877906944 = (1261816335947 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F03AtanValue.lo))) = q11EdgeS000G002082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082F03.g.hi = N3.frac (5047265343795) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5047265343795 : Int) * 1099511627776 = (5047265343795 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F03AtanValue.hi))) = q11EdgeS000G002082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082F03.l.lo = N3.frac (3905542693483) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905542693483 : Int) * 2199023255552 = (3905542693483 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.lo) = q11EdgeS000G002082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082F03.l.hi = N3.frac (3905542693485) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905542693485 : Int) * 2199023255552 = (3905542693485 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F03LogValue.hi) = q11EdgeS000G002082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082F03.a.lo = N3.frac (1726291412581) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726291412581 : Int) * 1099511627776 = (1726291412581 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082F03AtanValue.lo = q11EdgeS000G002082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082F03.a.hi = N3.frac (1726291412583) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726291412583 : Int) * 1099511627776 = (1726291412583 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082F03AtanValue.hi = q11EdgeS000G002082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082F03_exact : edge (q11EdgeS000G002082X + frequencyEdge 3) q11EdgeS000G002082Y = q11EdgeS000G002082F03 := by
  rw [q11EdgeS000G002082F03U_exact]
  exact q11EdgeS000G002082F03AtU_exact

end Li2Lean.P0.Q11Data
end
