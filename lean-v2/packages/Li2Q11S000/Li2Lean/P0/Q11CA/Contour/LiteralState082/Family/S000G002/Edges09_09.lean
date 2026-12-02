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
def q11EdgeS000G002082F00U : Rat := ((3633001607646642241629 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082F00LogArgument : Rat := ((13198730807877483065003249784264978020573641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082F00AtanArgument : Rat := ((3633001607646642241629 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082F00U_exact : q11EdgeS000G002082X + frequencyEdge 0 = q11EdgeS000G002082F00U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 2 + (1 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (3633001607646642241629 : Int) * 1250004595902350605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G002082X + frequencyEdge 0) = N3.frac (3633001607646642241629) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082F00U = N3.frac (3633001607646642241629) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633001607646642241629 : Int) * 1250004595902350605000 = (3633001607646642241629 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X + frequencyEdge 0) = q11EdgeS000G002082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082F00LogArgument_exact : q11EdgeS000G002082F00U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082F00LogArgument := by
  have hBridge1 : q11EdgeS000G002082F00U = N3.frac (3633001607646642241629) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633001607646642241629 : Int) * (3633001607646642241629 : Int) * (1562511489776998830916296564343866025000000 : Int) = (13198700681163087055402624784264978020573641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082F00U * q11EdgeS000G002082F00U) = N3.frac (13198700681163087055402624784264978020573641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00U ^ 2) = (q11EdgeS000G002082F00U * q11EdgeS000G002082F00U) := pow_two q11EdgeS000G002082F00U
  have hBridge8 : (q11EdgeS000G002082F00U ^ 2) = N3.frac (13198700681163087055402624784264978020573641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13198700681163087055402624784264978020573641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (13198730807877483065003249784264978020573641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082F00U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (13198730807877483065003249784264978020573641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082F00LogArgument = N3.frac (13198730807877483065003249784264978020573641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13198730807877483065003249784264978020573641 : Int) * 1562511489776998830916296564343866025000000 = (13198730807877483065003249784264978020573641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082F00U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082F00AtanArgument_exact : q11EdgeS000G002082F00U / q11EdgeS000G002082Y = q11EdgeS000G002082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G002082F00U = N3.frac (3633001607646642241629) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633001607646642241629 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (3633001607646642241629 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082F00U / q11EdgeS000G002082Y) = N3.frac (3633001607646642241629) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082F00AtanArgument = N3.frac (3633001607646642241629) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3633001607646642241629 : Int) * 5488780775000000000 = (3633001607646642241629 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082F00U / q11EdgeS000G002082Y) = q11EdgeS000G002082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082F00LogK : Int := 3
def q11EdgeS000G002082F00LogDown : Rat := ((1160964102511 : Rat) / 1099511627776)
def q11EdgeS000G002082F00LogUp : Rat := ((72560256407 : Rat) / 68719476736)
def q11EdgeS000G002082F00LogY : Rat := ((61452474735 : Rat) / 2260475730287)
theorem q11EdgeS000G002082F00LogK_exact : logRed q11EdgeS000G002082F00LogArgument = q11EdgeS000G002082F00LogK := by
  have hBridge1 : q11EdgeS000G002082F00LogArgument = N3.frac (13198730807877483065003249784264978020573641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (421025221544077034348903148525174781491961 : Int) * 13198730807877483065003249784264978020573641 + (-3556452927767171378797011770475840663359802 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082F00LogArgument.num = (13198730807877483065003249784264978020573641 : Int) ∧ q11EdgeS000G002082F00LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (421025221544077034348903148525174781491961) (-3556452927767171378797011770475840663359802) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13198730807877483065003249784264978020573641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13198730807877483065003249784264978020573641 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13198730807877483065003249784264978020573641 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12500091918215990647330372514750928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13198730807877483065003249784264978020573641 : Int) * 1 * (12500091918215990647330372514750928200000000 : Int) = (13198730807877483065003249784264978020573641 : Int) * 1562511489776998830916296564343866025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082F00LogArgument / pow2z (3 : Int)) = N3.frac (13198730807877483065003249784264978020573641) (12500091918215990647330372514750928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12500091918215990647330372514750928200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500091918215990647330372514750928199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13198730807877483065003249784264978020573641 : Int) * 3 ≤ (4 : Int) * 12500091918215990647330372514750928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10404175249231513394311740706208778738279077 rfl
  have hBridge42 : (q11EdgeS000G002082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12500091918215990647330372514750928200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500091918215990647330372514750928199999999 rfl
  have hInt45 : (2 : Int) * 12500091918215990647330372514750928200000000 ≤ (13198730807877483065003249784264978020573641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14596008587200467900349004323293077661720923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G002082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G002082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13198730807877483065003249784264978020573641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G002082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G002082F00LogDown_exact : rdn (q11EdgeS000G002082F00LogArgument / pow2z q11EdgeS000G002082F00LogK) = q11EdgeS000G002082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F00LogArgument = N3.frac (13198730807877483065003249784264978020573641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500091918215990647330372514750928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13198730807877483065003249784264978020573641 : Int) * 1 * (12500091918215990647330372514750928200000000 : Int) = (13198730807877483065003249784264978020573641 : Int) * 1562511489776998830916296564343866025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F00LogArgument / pow2z q11EdgeS000G002082F00LogK) = N3.frac (13198730807877483065003249784264978020573641) (12500091918215990647330372514750928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500091918215990647330372514750928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160964102511 : Int) * 12500091918215990647330372514750928200000000 ≤ (13198730807877483065003249784264978020573641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9978934252920944327993348692585722989052416 rfl
  have hInt18 : (13198730807877483065003249784264978020573641 : Int) * 1099511627776 < ((1160964102511 : Int)+1) * 12500091918215990647330372514750928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2521157665295046319337023822165205210947583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082F00LogArgument / pow2z q11EdgeS000G002082F00LogK)) = N3.frac (1160964102511) 1099511627776 := root129_rdn_cert (1160964102511 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F00LogDown = N3.frac (1160964102511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160964102511 : Int) * 1099511627776 = (1160964102511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082F00LogArgument / pow2z q11EdgeS000G002082F00LogK)) = q11EdgeS000G002082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F00LogUp_exact : rup (q11EdgeS000G002082F00LogArgument / pow2z q11EdgeS000G002082F00LogK) = q11EdgeS000G002082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F00LogArgument = N3.frac (13198730807877483065003249784264978020573641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500091918215990647330372514750928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13198730807877483065003249784264978020573641 : Int) * 1 * (12500091918215990647330372514750928200000000 : Int) = (13198730807877483065003249784264978020573641 : Int) * 1562511489776998830916296564343866025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F00LogArgument / pow2z q11EdgeS000G002082F00LogK) = N3.frac (13198730807877483065003249784264978020573641) (12500091918215990647330372514750928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500091918215990647330372514750928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160964102512 : Int)-1) * 12500091918215990647330372514750928200000000 < (13198730807877483065003249784264978020573641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9978934252920944327993348692585722989052415 rfl
  have hInt18 : (13198730807877483065003249784264978020573641 : Int) * 1099511627776 ≤ (1160964102512 : Int) * 12500091918215990647330372514750928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2521157665295046319337023822165205210947584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082F00LogArgument / pow2z q11EdgeS000G002082F00LogK)) = N3.frac (1160964102512) 1099511627776 := root129_rup_cert (1160964102512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F00LogUp = N3.frac (72560256407) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160964102512 : Int) * 68719476736 = (72560256407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082F00LogArgument / pow2z q11EdgeS000G002082F00LogK)) = q11EdgeS000G002082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F00LogY_exact : logCoordinate q11EdgeS000G002082F00LogDown = q11EdgeS000G002082F00LogY := by
  have hBridge1 : q11EdgeS000G002082F00LogDown = N3.frac (1160964102511) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160964102511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61452474735 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082F00LogDown - (1 : Rat)) = N3.frac (61452474735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160964102511 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260475730287 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082F00LogDown + (1 : Rat)) = N3.frac (2260475730287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61452474735 : Int) * 1099511627776 * (2260475730287 : Int) = (61452474735 : Int) * 1099511627776 * (2260475730287 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082F00LogDown - (1 : Rat)) / (q11EdgeS000G002082F00LogDown + (1 : Rat))) = N3.frac (61452474735) (2260475730287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082F00LogDown = ((q11EdgeS000G002082F00LogDown - (1 : Rat)) / (q11EdgeS000G002082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082F00LogDown = N3.frac (61452474735) (2260475730287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt23 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61452474735 : Int) * 2260475730287 = (61452474735 : Int) * 2260475730287 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082F00LogDown = q11EdgeS000G002082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082F00LogH0 : Rat := ((268284903165943029799177883732184920928139678661281068857709717445342807612799929813099023584838316864551755117654805163909148 : Rat) / 268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373)
def q11EdgeS000G002082F00LogH1 : Rat := ((52514853013191857119333031080537682564330037240749723327531861284823138275193031836057799470903519597 : Rat) / 157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751)
def q11EdgeS000G002082F00LogH2 : Rat := ((10278249401364405524732889495437551702434812033306702878082101811667484854368 : Rat) / 51364116334017460013240713747899566492435634609972606102067943429278646122465)
def q11EdgeS000G002082F00LogH3 : Rat := ((287370247025514342398338495509145852465353467188471 : Rat) / 2010435384680012250616656276132118581520093308736397)
def q11EdgeS000G002082F00LogH4 : Rat := ((56241243459241507980008084 : Rat) / 505865302194438050941134531)
def q11EdgeS000G002082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F00LogP1 : Rat := ((3776406651055813320225 : Rat) / 5109750527216545969102369)
def q11EdgeS000G002082F00LogP2 : Rat := ((14261247194138583388427280759664538394050625 : Rat) / 26109550450389769488528003586131410149611601412161)
def q11EdgeS000G002082F00LogP3 : Rat := ((53856268756296002080229238988327652700302777225670829767986390625 : Rat) / 133413289179266129904521334410128744136196453532396379485890762153970509409)
def q11EdgeS000G002082F00LogP4 : Rat := ((203383171532325617554706344969180159681705103946179234332265795546016133748395062890625 : Rat) / 681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921)
def q11EdgeS000G002082F00LogP5 : Rat := ((768057561687499813712385191125064051726837367571029247611021106970813568937368853271635138771798467275390625 : Rat) / 3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849)
def q11EdgeS000G002082F00LogP6 : Rat := ((2900497684350384922706409555320955258463047698033232503816523855095717561898722737387122528479718513960023705926252435215087890625 : Rat) / 17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281)
theorem q11EdgeS000G002082F00LogH6_exact : hsum (q11EdgeS000G002082F00LogY ^ 2) 6 0 = q11EdgeS000G002082F00LogH6 := by
  have hBridge1 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt2 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge6 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge8 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082F00LogH5_exact : hsum (q11EdgeS000G002082F00LogY ^ 2) 5 1 = q11EdgeS000G002082F00LogH5 := by
  have hBridge1 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt2 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge6 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge8 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776406651055813320225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109750527216545969102369 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH6)) = q11EdgeS000G002082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 5 0 q11EdgeS000G002082F00LogH6 q11EdgeS000G002082F00LogH5 q11EdgeS000G002082F00LogH6_exact hBridge32
theorem q11EdgeS000G002082F00LogH4_exact : hsum (q11EdgeS000G002082F00LogY ^ 2) 4 2 = q11EdgeS000G002082F00LogH4 := by
  have hBridge1 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt2 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge6 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge8 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F00LogH4 = N3.frac (56241243459241507980008084) (505865302194438050941134531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56207255799382005660126059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776406651055813320225 : Int) * (1 : Int) * (56207255799382005660126059 : Int) = (3776406651055813320225 : Int) * 5109750527216545969102369 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH5) = N3.frac (3776406651055813320225) (56207255799382005660126059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56207255799382005660126059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505865302194438050941134531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56207255799382005660126059 + (3776406651055813320225 : Int) * 9) * (505865302194438050941134531 : Int) = (56241243459241507980008084 : Int) * 9 * 56207255799382005660126059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH5)) = N3.frac (56241243459241507980008084) (505865302194438050941134531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505865302194438050941134531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505865302194438050941134531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56241243459241507980008084 : Int) * 505865302194438050941134531 = (56241243459241507980008084 : Int) * 505865302194438050941134531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH5)) = q11EdgeS000G002082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 4 1 q11EdgeS000G002082F00LogH5 q11EdgeS000G002082F00LogH4 q11EdgeS000G002082F00LogH5_exact hBridge32
theorem q11EdgeS000G002082F00LogH3_exact : hsum (q11EdgeS000G002082F00LogY ^ 2) 3 3 = q11EdgeS000G002082F00LogH3 := by
  have hBridge1 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt2 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge6 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge8 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F00LogH3 = N3.frac (287370247025514342398338495509145852465353467188471) (2010435384680012250616656276132118581520093308736397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F00LogH4 = N3.frac (56241243459241507980008084) (505865302194438050941134531) := rfl
  have hInt19 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505865302194438050941134531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287205054954287464373808039447445511645727615533771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776406651055813320225 : Int) * (56241243459241507980008084 : Int) * (287205054954287464373808039447445511645727615533771 : Int) = (23598867318125432075779437385762974232264522100 : Int) * 5109750527216545969102369 * 505865302194438050941134531 := rfl
  have hBridge23 : ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH4) = N3.frac (23598867318125432075779437385762974232264522100) (287205054954287464373808039447445511645727615533771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287205054954287464373808039447445511645727615533771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2010435384680012250616656276132118581520093308736397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287205054954287464373808039447445511645727615533771 + (23598867318125432075779437385762974232264522100 : Int) * 7) * (2010435384680012250616656276132118581520093308736397 : Int) = (287370247025514342398338495509145852465353467188471 : Int) * 7 * 287205054954287464373808039447445511645727615533771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH4)) = N3.frac (287370247025514342398338495509145852465353467188471) (2010435384680012250616656276132118581520093308736397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2010435384680012250616656276132118581520093308736397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2010435384680012250616656276132118581520093308736397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287370247025514342398338495509145852465353467188471 : Int) * 2010435384680012250616656276132118581520093308736397 = (287370247025514342398338495509145852465353467188471 : Int) * 2010435384680012250616656276132118581520093308736397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH4)) = q11EdgeS000G002082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 3 2 q11EdgeS000G002082F00LogH4 q11EdgeS000G002082F00LogH3 q11EdgeS000G002082F00LogH4_exact hBridge32
theorem q11EdgeS000G002082F00LogH2_exact : hsum (q11EdgeS000G002082F00LogY ^ 2) 2 4 = q11EdgeS000G002082F00LogH2 := by
  have hBridge1 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt2 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge6 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge8 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F00LogH2 = N3.frac (10278249401364405524732889495437551702434812033306702878082101811667484854368) (51364116334017460013240713747899566492435634609972606102067943429278646122465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F00LogH3 = N3.frac (287370247025514342398338495509145852465353467188471) (2010435384680012250616656276132118581520093308736397) := rfl
  have hInt19 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2010435384680012250616656276132118581520093308736397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10272823266803492002648142749579913298487126921994521220413588685855729224493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776406651055813320225 : Int) * (287370247025514342398338495509145852465353467188471 : Int) * (10272823266803492002648142749579913298487126921994521220413588685855729224493 : Int) = (1085226912182704416949349171527680789537022262436331533702625162351125975 : Int) * 5109750527216545969102369 * 2010435384680012250616656276132118581520093308736397 := rfl
  have hBridge23 : ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH3) = N3.frac (1085226912182704416949349171527680789537022262436331533702625162351125975) (10272823266803492002648142749579913298487126921994521220413588685855729224493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10272823266803492002648142749579913298487126921994521220413588685855729224493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51364116334017460013240713747899566492435634609972606102067943429278646122465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10272823266803492002648142749579913298487126921994521220413588685855729224493 + (1085226912182704416949349171527680789537022262436331533702625162351125975 : Int) * 5) * (51364116334017460013240713747899566492435634609972606102067943429278646122465 : Int) = (10278249401364405524732889495437551702434812033306702878082101811667484854368 : Int) * 5 * 10272823266803492002648142749579913298487126921994521220413588685855729224493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH3)) = N3.frac (10278249401364405524732889495437551702434812033306702878082101811667484854368) (51364116334017460013240713747899566492435634609972606102067943429278646122465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51364116334017460013240713747899566492435634609972606102067943429278646122465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51364116334017460013240713747899566492435634609972606102067943429278646122465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10278249401364405524732889495437551702434812033306702878082101811667484854368 : Int) * 51364116334017460013240713747899566492435634609972606102067943429278646122465 = (10278249401364405524732889495437551702434812033306702878082101811667484854368 : Int) * 51364116334017460013240713747899566492435634609972606102067943429278646122465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH3)) = q11EdgeS000G002082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 2 3 q11EdgeS000G002082F00LogH3 q11EdgeS000G002082F00LogH2 q11EdgeS000G002082F00LogH3_exact hBridge32
theorem q11EdgeS000G002082F00LogH1_exact : hsum (q11EdgeS000G002082F00LogY ^ 2) 1 5 = q11EdgeS000G002082F00LogH1 := by
  have hBridge1 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt2 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge6 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge8 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F00LogH1 = N3.frac (52514853013191857119333031080537682564330037240749723327531861284823138275193031836057799470903519597) (157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F00LogH2 = N3.frac (10278249401364405524732889495437551702434812033306702878082101811667484854368) (51364116334017460013240713747899566492435634609972606102067943429278646122465) := rfl
  have hInt19 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51364116334017460013240713747899566492435634609972606102067943429278646122465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52491564103551543335698959163533790316136099485666019974923137651755730136380992197112820363699123917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776406651055813320225 : Int) * (10278249401364405524732889495437551702434812033306702878082101811667484854368 : Int) * (52491564103551543335698959163533790316136099485666019974923137651755730136380992197112820363699123917 : Int) = (7762969880104594544690639001297416064645918361234450869574544355802712937346546314993035734798560 : Int) * 5109750527216545969102369 * 51364116334017460013240713747899566492435634609972606102067943429278646122465 := rfl
  have hBridge23 : ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH2) = N3.frac (7762969880104594544690639001297416064645918361234450869574544355802712937346546314993035734798560) (52491564103551543335698959163533790316136099485666019974923137651755730136380992197112820363699123917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52491564103551543335698959163533790316136099485666019974923137651755730136380992197112820363699123917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52491564103551543335698959163533790316136099485666019974923137651755730136380992197112820363699123917 + (7762969880104594544690639001297416064645918361234450869574544355802712937346546314993035734798560 : Int) * 3) * (157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751 : Int) = (52514853013191857119333031080537682564330037240749723327531861284823138275193031836057799470903519597 : Int) * 3 * 52491564103551543335698959163533790316136099485666019974923137651755730136380992197112820363699123917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH2)) = N3.frac (52514853013191857119333031080537682564330037240749723327531861284823138275193031836057799470903519597) (157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52514853013191857119333031080537682564330037240749723327531861284823138275193031836057799470903519597 : Int) * 157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751 = (52514853013191857119333031080537682564330037240749723327531861284823138275193031836057799470903519597 : Int) * 157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH2)) = q11EdgeS000G002082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 1 4 q11EdgeS000G002082F00LogH2 q11EdgeS000G002082F00LogH1 q11EdgeS000G002082F00LogH2_exact hBridge32
theorem q11EdgeS000G002082F00LogH0_exact : hsum (q11EdgeS000G002082F00LogY ^ 2) 0 6 = q11EdgeS000G002082F00LogH0 := by
  have hBridge1 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt2 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge6 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge8 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F00LogH0 = N3.frac (268284903165943029799177883732184920928139678661281068857709717445342807612799929813099023584838316864551755117654805163909148) (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F00LogH1 = N3.frac (52514853013191857119333031080537682564330037240749723327531861284823138275193031836057799470903519597) (157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751) := rfl
  have hInt19 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776406651055813320225 : Int) * (52514853013191857119333031080537682564330037240749723327531861284823138275193031836057799470903519597 : Int) * (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 : Int) = (66105813399412049424095014175765333864726871812395764977201770699191731024637249161195406133966282016299337785448974649775 : Int) * 5109750527216545969102369 * 157474692310654630007096877490601370948408298456998059924769412955267190409142976591338461091097371751 := rfl
  have hBridge23 : ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH1) = N3.frac (66105813399412049424095014175765333864726871812395764977201770699191731024637249161195406133966282016299337785448974649775) (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 + (66105813399412049424095014175765333864726871812395764977201770699191731024637249161195406133966282016299337785448974649775 : Int) * 1) * (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 : Int) = (268284903165943029799177883732184920928139678661281068857709717445342807612799929813099023584838316864551755117654805163909148 : Int) * 1 * 268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH1)) = N3.frac (268284903165943029799177883732184920928139678661281068857709717445342807612799929813099023584838316864551755117654805163909148) (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268284903165943029799177883732184920928139678661281068857709717445342807612799929813099023584838316864551755117654805163909148 : Int) * 268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 = (268284903165943029799177883732184920928139678661281068857709717445342807612799929813099023584838316864551755117654805163909148 : Int) * 268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F00LogY ^ 2) * q11EdgeS000G002082F00LogH1)) = q11EdgeS000G002082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 0 5 q11EdgeS000G002082F00LogH1 q11EdgeS000G002082F00LogH0 q11EdgeS000G002082F00LogH1_exact hBridge32
theorem q11EdgeS000G002082F00LogP0_exact : (q11EdgeS000G002082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F00LogP0 := by
  have hBridge1 : q11EdgeS000G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082F00LogP1_exact : (q11EdgeS000G002082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F00LogP1 := by
  have hBridge1 : q11EdgeS000G002082F00LogP1 = N3.frac (3776406651055813320225) (5109750527216545969102369) := rfl
  have hBridge2 : q11EdgeS000G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt4 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge8 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge10 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3776406651055813320225 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 1 * 5109750527216545969102369 := rfl
  have hBridge15 : (q11EdgeS000G002082F00LogP0 * (q11EdgeS000G002082F00LogY ^ 2)) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3776406651055813320225 : Int) * 5109750527216545969102369 = (3776406651055813320225 : Int) * 5109750527216545969102369 := rfl
  have hBridge19 : (q11EdgeS000G002082F00LogP0 * (q11EdgeS000G002082F00LogY ^ 2)) = q11EdgeS000G002082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 0 q11EdgeS000G002082F00LogP0 q11EdgeS000G002082F00LogP1 q11EdgeS000G002082F00LogP0_exact hBridge19
theorem q11EdgeS000G002082F00LogP2_exact : (q11EdgeS000G002082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F00LogP2 := by
  have hBridge1 : q11EdgeS000G002082F00LogP2 = N3.frac (14261247194138583388427280759664538394050625) (26109550450389769488528003586131410149611601412161) := rfl
  have hBridge2 : q11EdgeS000G002082F00LogP1 = N3.frac (3776406651055813320225) (5109750527216545969102369) := rfl
  have hBridge3 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt4 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge8 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge10 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge9.trans hBridge8
  have hInt11 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26109550450389769488528003586131410149611601412161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3776406651055813320225 : Int) * (3776406651055813320225 : Int) * (26109550450389769488528003586131410149611601412161 : Int) = (14261247194138583388427280759664538394050625 : Int) * 5109750527216545969102369 * 5109750527216545969102369 := rfl
  have hBridge15 : (q11EdgeS000G002082F00LogP1 * (q11EdgeS000G002082F00LogY ^ 2)) = N3.frac (14261247194138583388427280759664538394050625) (26109550450389769488528003586131410149611601412161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26109550450389769488528003586131410149611601412161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26109550450389769488528003586131410149611601412161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14261247194138583388427280759664538394050625 : Int) * 26109550450389769488528003586131410149611601412161 = (14261247194138583388427280759664538394050625 : Int) * 26109550450389769488528003586131410149611601412161 := rfl
  have hBridge19 : (q11EdgeS000G002082F00LogP1 * (q11EdgeS000G002082F00LogY ^ 2)) = q11EdgeS000G002082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 1 q11EdgeS000G002082F00LogP1 q11EdgeS000G002082F00LogP2 q11EdgeS000G002082F00LogP1_exact hBridge19
theorem q11EdgeS000G002082F00LogP3_exact : (q11EdgeS000G002082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F00LogP3 := by
  have hBridge1 : q11EdgeS000G002082F00LogP3 = N3.frac (53856268756296002080229238988327652700302777225670829767986390625) (133413289179266129904521334410128744136196453532396379485890762153970509409) := rfl
  have hBridge2 : q11EdgeS000G002082F00LogP2 = N3.frac (14261247194138583388427280759664538394050625) (26109550450389769488528003586131410149611601412161) := rfl
  have hBridge3 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt4 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge8 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge10 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge9.trans hBridge8
  have hInt11 : (26109550450389769488528003586131410149611601412161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133413289179266129904521334410128744136196453532396379485890762153970509409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14261247194138583388427280759664538394050625 : Int) * (3776406651055813320225 : Int) * (133413289179266129904521334410128744136196453532396379485890762153970509409 : Int) = (53856268756296002080229238988327652700302777225670829767986390625 : Int) * 26109550450389769488528003586131410149611601412161 * 5109750527216545969102369 := rfl
  have hBridge15 : (q11EdgeS000G002082F00LogP2 * (q11EdgeS000G002082F00LogY ^ 2)) = N3.frac (53856268756296002080229238988327652700302777225670829767986390625) (133413289179266129904521334410128744136196453532396379485890762153970509409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133413289179266129904521334410128744136196453532396379485890762153970509409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133413289179266129904521334410128744136196453532396379485890762153970509409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53856268756296002080229238988327652700302777225670829767986390625 : Int) * 133413289179266129904521334410128744136196453532396379485890762153970509409 = (53856268756296002080229238988327652700302777225670829767986390625 : Int) * 133413289179266129904521334410128744136196453532396379485890762153970509409 := rfl
  have hBridge19 : (q11EdgeS000G002082F00LogP2 * (q11EdgeS000G002082F00LogY ^ 2)) = q11EdgeS000G002082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 2 q11EdgeS000G002082F00LogP2 q11EdgeS000G002082F00LogP3 q11EdgeS000G002082F00LogP2_exact hBridge19
theorem q11EdgeS000G002082F00LogP4_exact : (q11EdgeS000G002082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F00LogP4 := by
  have hBridge1 : q11EdgeS000G002082F00LogP4 = N3.frac (203383171532325617554706344969180159681705103946179234332265795546016133748395062890625) (681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921) := rfl
  have hBridge2 : q11EdgeS000G002082F00LogP3 = N3.frac (53856268756296002080229238988327652700302777225670829767986390625) (133413289179266129904521334410128744136196453532396379485890762153970509409) := rfl
  have hBridge3 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt4 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge8 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge10 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge9.trans hBridge8
  have hInt11 : (133413289179266129904521334410128744136196453532396379485890762153970509409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53856268756296002080229238988327652700302777225670829767986390625 : Int) * (3776406651055813320225 : Int) * (681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921 : Int) = (203383171532325617554706344969180159681705103946179234332265795546016133748395062890625 : Int) * 133413289179266129904521334410128744136196453532396379485890762153970509409 * 5109750527216545969102369 := rfl
  have hBridge15 : (q11EdgeS000G002082F00LogP3 * (q11EdgeS000G002082F00LogY ^ 2)) = N3.frac (203383171532325617554706344969180159681705103946179234332265795546016133748395062890625) (681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203383171532325617554706344969180159681705103946179234332265795546016133748395062890625 : Int) * 681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921 = (203383171532325617554706344969180159681705103946179234332265795546016133748395062890625 : Int) * 681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921 := rfl
  have hBridge19 : (q11EdgeS000G002082F00LogP3 * (q11EdgeS000G002082F00LogY ^ 2)) = q11EdgeS000G002082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 3 q11EdgeS000G002082F00LogP3 q11EdgeS000G002082F00LogP4 q11EdgeS000G002082F00LogP3_exact hBridge19
theorem q11EdgeS000G002082F00LogP5_exact : (q11EdgeS000G002082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F00LogP5 := by
  have hBridge1 : q11EdgeS000G002082F00LogP5 = N3.frac (768057561687499813712385191125064051726837367571029247611021106970813568937368853271635138771798467275390625) (3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849) := rfl
  have hBridge2 : q11EdgeS000G002082F00LogP4 = N3.frac (203383171532325617554706344969180159681705103946179234332265795546016133748395062890625) (681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921) := rfl
  have hBridge3 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt4 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge8 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge10 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge9.trans hBridge8
  have hInt11 : (681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203383171532325617554706344969180159681705103946179234332265795546016133748395062890625 : Int) * (3776406651055813320225 : Int) * (3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849 : Int) = (768057561687499813712385191125064051726837367571029247611021106970813568937368853271635138771798467275390625 : Int) * 681708624721448614749337131993945328780988305008649610063936852620204287485467431131335329398689921 * 5109750527216545969102369 := rfl
  have hBridge15 : (q11EdgeS000G002082F00LogP4 * (q11EdgeS000G002082F00LogY ^ 2)) = N3.frac (768057561687499813712385191125064051726837367571029247611021106970813568937368853271635138771798467275390625) (3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (768057561687499813712385191125064051726837367571029247611021106970813568937368853271635138771798467275390625 : Int) * 3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849 = (768057561687499813712385191125064051726837367571029247611021106970813568937368853271635138771798467275390625 : Int) * 3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849 := rfl
  have hBridge19 : (q11EdgeS000G002082F00LogP4 * (q11EdgeS000G002082F00LogY ^ 2)) = q11EdgeS000G002082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 4 q11EdgeS000G002082F00LogP4 q11EdgeS000G002082F00LogP5 q11EdgeS000G002082F00LogP4_exact hBridge19
theorem q11EdgeS000G002082F00LogP6_exact : (q11EdgeS000G002082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F00LogP6 := by
  have hBridge1 : q11EdgeS000G002082F00LogP6 = N3.frac (2900497684350384922706409555320955258463047698033232503816523855095717561898722737387122528479718513960023705926252435215087890625) (17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281) := rfl
  have hBridge2 : q11EdgeS000G002082F00LogP5 = N3.frac (768057561687499813712385191125064051726837367571029247611021106970813568937368853271635138771798467275390625) (3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849) := rfl
  have hBridge3 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hInt4 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge8 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge10 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge9.trans hBridge8
  have hInt11 : (3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (768057561687499813712385191125064051726837367571029247611021106970813568937368853271635138771798467275390625 : Int) * (3776406651055813320225 : Int) * (17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281 : Int) = (2900497684350384922706409555320955258463047698033232503816523855095717561898722737387122528479718513960023705926252435215087890625 : Int) * 3483361004578488542204594658675443579146427945317774975230292411359007998464614189142049716606550007565395529608692937522849 * 5109750527216545969102369 := rfl
  have hBridge15 : (q11EdgeS000G002082F00LogP5 * (q11EdgeS000G002082F00LogY ^ 2)) = N3.frac (2900497684350384922706409555320955258463047698033232503816523855095717561898722737387122528479718513960023705926252435215087890625) (17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2900497684350384922706409555320955258463047698033232503816523855095717561898722737387122528479718513960023705926252435215087890625 : Int) * 17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281 = (2900497684350384922706409555320955258463047698033232503816523855095717561898722737387122528479718513960023705926252435215087890625 : Int) * 17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281 := rfl
  have hBridge19 : (q11EdgeS000G002082F00LogP5 * (q11EdgeS000G002082F00LogY ^ 2)) = q11EdgeS000G002082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00LogY ^ 2) 5 q11EdgeS000G002082F00LogP5 q11EdgeS000G002082F00LogP6 q11EdgeS000G002082F00LogP5_exact hBridge19
def q11EdgeS000G002082F00LogPositive : QI := ⟨((2346166738335 : Rat) / 1099511627776), ((2346166738337 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082F00LogPositive_exact : logPos q11EdgeS000G002082F00LogArgument q11EdgeS000G002082F00LogK = q11EdgeS000G002082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082F00LogArgument q11EdgeS000G002082F00LogK q11EdgeS000G002082F00LogDown q11EdgeS000G002082F00LogUp q11EdgeS000G002082F00LogY q11EdgeS000G002082F00LogH0 q11EdgeS000G002082F00LogP6 q11EdgeS000G002082F00LogPositive
    q11EdgeS000G002082F00LogDown_exact q11EdgeS000G002082F00LogUp_exact q11EdgeS000G002082F00LogY_exact q11EdgeS000G002082F00LogH0_exact q11EdgeS000G002082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F00LogDown = N3.frac (1160964102511) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082F00LogUp = N3.frac (72560256407) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G002082F00LogY = N3.frac (61452474735) (2260475730287) := rfl
  have hBridge7 : q11EdgeS000G002082F00LogH0 = N3.frac (268284903165943029799177883732184920928139678661281068857709717445342807612799929813099023584838316864551755117654805163909148) (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373) := rfl
  have hBridge8 : q11EdgeS000G002082F00LogP6 = N3.frac (2900497684350384922706409555320955258463047698033232503816523855095717561898722737387122528479718513960023705926252435215087890625) (17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160964102511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160964102510 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260475730287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260475730286 rfl
  have hInt15 : (0 : Int) * 2260475730287 ≤ (61452474735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61452474735 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G002082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61452474735 : Int) * (268284903165943029799177883732184920928139678661281068857709717445342807612799929813099023584838316864551755117654805163909148 : Int) * (606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 : Int) = (16486771233587035551183331023822861359684476353483393506712201721273917628239553349449241018900445796178791148467588866786474451305375780 : Int) * 2260475730287 * 268218797352543617749753788718009155594274951789468673092732515674643615881775292563937828178704350582535455779869356189259373 := rfl
  have hBridge21 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0) = N3.frac (16486771233587035551183331023822861359684476353483393506712201721273917628239553349449241018900445796178791148467588866786474451305375780) (606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (16486771233587035551183331023822861359684476353483393506712201721273917628239553349449241018900445796178791148467588866786474451305375780 : Int) * (606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 : Int) = (32973542467174071102366662047645722719368952706966787013424403442547835256479106698898482037800891592357582296935177733572948902610751560 : Int) * 1 * 606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) = N3.frac (32973542467174071102366662047645722719368952706966787013424403442547835256479106698898482037800891592357582296935177733572948902610751560) (606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40234446522642005655399146035734776061702120440073165970237443733841978197161209350201336566301509222696394818666864115511671128803586786613583420892881661033647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61452474735 : Int) * (2900497684350384922706409555320955258463047698033232503816523855095717561898722737387122528479718513960023705926252435215087890625 : Int) * (40234446522642005655399146035734776061702120440073165970237443733841978197161209350201336566301509222696394818666864115511671128803586786613583420892881661033647 : Int) = (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375 : Int) * 2260475730287 * 17799105729630489025863239719593019590694266740720065778211555872575221881162210341584946898884258077266157044955964664840400330241277083666957529281 := rfl
  have hBridge31 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) = N3.frac (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375) (40234446522642005655399146035734776061702120440073165970237443733841978197161209350201336566301509222696394818666864115511671128803586786613583420892881661033647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260475730287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61452474735 : Int) * (61452474735 : Int) * (5109750527216545969102369 : Int) = (3776406651055813320225 : Int) * 2260475730287 * 2260475730287 := rfl
  have hBridge36 : (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) = N3.frac (3776406651055813320225) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G002082F00LogY ^ 2) = (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogY) := pow_two q11EdgeS000G002082F00LogY
  have hBridge38 : (q11EdgeS000G002082F00LogY ^ 2) = N3.frac (3776406651055813320225) (5109750527216545969102369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109750527216545969102369 - (3776406651055813320225 : Int) * 1) * (5109750527216545969102369 : Int) = (5105974120565490155782144 : Int) * 1 * 5109750527216545969102369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2)) = N3.frac (5105974120565490155782144) (5109750527216545969102369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40234446522642005655399146035734776061702120440073165970237443733841978197161209350201336566301509222696394818666864115511671128803586786613583420892881661033647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109750527216545969102369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40204710896481715896831618399620973647227033190150795237353730540326298258732260555175358647698093665866543267753334592827547213159004876642956253013346428649472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105974120565490155782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375 : Int) * 5109750527216545969102369 * (40204710896481715896831618399620973647227033190150795237353730540326298258732260555175358647698093665866543267753334592827547213159004876642956253013346428649472 : Int) = (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375 : Int) * 40234446522642005655399146035734776061702120440073165970237443733841978197161209350201336566301509222696394818666864115511671128803586786613583420892881661033647 * (5105974120565490155782144 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))) = N3.frac (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375) (40204710896481715896831618399620973647227033190150795237353730540326298258732260555175358647698093665866543267753334592827547213159004876642956253013346428649472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40204710896481715896831618399620973647227033190150795237353730540326298258732260555175358647698093665866543267753334592827547213159004876642956253013346428649472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20102355448240857948415809199810486823613516595075397618676865270163149129366130277587679323849046832933271633876667296413773606579502438321478126506673214324736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375 : Int) * (20102355448240857948415809199810486823613516595075397618676865270163149129366130277587679323849046832933271633876667296413773606579502438321478126506673214324736 : Int) = (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375 : Int) * 1 * 40204710896481715896831618399620973647227033190150795237353730540326298258732260555175358647698093665866543267753334592827547213159004876642956253013346428649472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2)))) = N3.frac (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375) (20102355448240857948415809199810486823613516595075397618676865270163149129366130277587679323849046832933271633876667296413773606579502438321478126506673214324736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G002082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G002082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G002082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G002082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((72560256407 : Int) * 1099511627776 - (1160964102511 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G002082F00LogUp - q11EdgeS000G002082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160964102511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160964102511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160964102511 : Int) = (1 : Int) * 1099511627776 * (1160964102511 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G002082F00LogUp - q11EdgeS000G002082F00LogDown) / q11EdgeS000G002082F00LogDown) = N3.frac (1) (1160964102511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20102355448240857948415809199810486823613516595075397618676865270163149129366130277587679323849046832933271633876667296413773606579502438321478126506673214324736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((32973542467174071102366662047645722719368952706966787013424403442547835256479106698898482037800891592357582296935177733572948902610751560 : Int) * 20102355448240857948415809199810486823613516595075397618676865270163149129366130277587679323849046832933271633876667296413773606579502438321478126506673214324736 - (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375 : Int) * 606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051) * (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 : Int) = (84181027250378985111363034151266465550158758251155456191151793147324159681871542650160457721376391336213682280925009768371807556879415054332739982920569032900445 : Int) * 606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 * 20102355448240857948415809199810486823613516595075397618676865270163149129366130277587679323849046832933271633876667296413773606579502438321478126506673214324736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))))) = N3.frac (84181027250378985111363034151266465550158758251155456191151793147324159681871542650160457721376391336213682280925009768371807556879415054332739982920569032900445) (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G002082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((84181027250378985111363034151266465550158758251155456191151793147324159681871542650160457721376391336213682280925009768371807556879415054332739982920569032900445 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672) * (738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 : Int) = (1574950146012879580458038085174848651579136092521707332454587968375595510922535194886352205789870903142355858390267491686594450368484775429729494013961046620247092201504902453761 : Int) * 1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))))) + ((q11EdgeS000G002082F00LogK : Rat) * L2.lo)) = N3.frac (1574950146012879580458038085174848651579136092521707332454587968375595510922535194886352205789870903142355858390267491686594450368484775429729494013961046620247092201504902453761) (738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20102355448240857948415809199810486823613516595075397618676865270163149129366130277587679323849046832933271633876667296413773606579502438321478126506673214324736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((32973542467174071102366662047645722719368952706966787013424403442547835256479106698898482037800891592357582296935177733572948902610751560 : Int) * 20102355448240857948415809199810486823613516595075397618676865270163149129366130277587679323849046832933271633876667296413773606579502438321478126506673214324736 + (178242760666468034350140561020923587836765833594487129631165723280794384479277057648052187095749219939040101588434097548287412889437255859375 : Int) * 606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051) * (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 : Int) = (84181027250378985138812419293902542840080404648377688718013731520875177645071064035402792931185058214013719093670389638983983201498266076769001567893906435244195 : Int) * 606302081822191896529895671166786847500720883122570916285003400241990702098818315912500442792721444024520908272070578045368604567834730051 * 20102355448240857948415809199810486823613516595075397618676865270163149129366130277587679323849046832933271633876667296413773606579502438321478126506673214324736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))))) = N3.frac (84181027250378985138812419293902542840080404648377688718013731520875177645071064035402792931185058214013719093670389638983983201498266076769001567893906435244195) (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160964102511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((84181027250378985138812419293902542840080404648377688718013731520875177645071064035402792931185058214013719093670389638983983201498266076769001567893906435244195 : Int) * 1160964102511 + (1 : Int) * 1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672) * (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 : Int) = (84181027251712257516629010798610187150584504320143978909084799908656217475746596093745450583455130943296410938239074143609523810987507042341612833994147542237347 : Int) * 1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 * 1160964102511 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))))) + ((q11EdgeS000G002082F00LogUp - q11EdgeS000G002082F00LogDown) / q11EdgeS000G002082F00LogDown)) = N3.frac (84181027251712257516629010798610187150584504320143978909084799908656217475746596093745450583455130943296410938239074143609523810987507042341612833994147542237347) (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G002082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((84181027251712257516629010798610187150584504320143978909084799908656217475746596093745450583455130943296410938239074143609523810987507042341612833994147542237347 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672) * (738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 : Int) = (1574950146013515334285090020731206683703898531293024216101642511439138103278162926839492788976479368194581678255076143703065026655531971881622563545494022566954418826958394385919 : Int) * 1547881369514546062028017308385407485418240777820805616638118625802562482961192031374251307936376606135861915808503381823860567706621687750753815741013837503004672 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))))) + ((q11EdgeS000G002082F00LogUp - q11EdgeS000G002082F00LogDown) / q11EdgeS000G002082F00LogDown)) + ((q11EdgeS000G002082F00LogK : Rat) * L2.hi)) = N3.frac (1574950146013515334285090020731206683703898531293024216101642511439138103278162926839492788976479368194581678255076143703065026655531971881622563545494022566954418826958394385919) (738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346166738335 : Int) * 738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 ≤ (1574950146012879580458038085174848651579136092521707332454587968375595510922535194886352205789870903142355858390267491686594450368484775429729494013961046620247092201504902453761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204796207474447823922209401486277363319274402307786075576956859704982821809442540627258790254632871299160730249395094841752307952494684200670906971617967247410693778853683265536 rfl
  have hInt114 : (1574950146012879580458038085174848651579136092521707332454587968375595510922535194886352205789870903142355858390267491686594450368484775429729494013961046620247092201504902453761 : Int) * 1099511627776 < ((2346166738335 : Int)+1) * 738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533291146000429563137964257068470926465271867023576465926052281169194387549341196256978169172426591312925525686513881629128471173969056982969485208354603888589306221146316734463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))))) + ((q11EdgeS000G002082F00LogK : Rat) * L2.lo))) = N3.frac (2346166738335) 1099511627776 := root129_rdn_cert (2346166738335 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346166738337 : Int)-1) * 738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 < (1574950146013515334285090020731206683703898531293024216101642511439138103278162926839492788976479368194581678255076143703065026655531971881622563545494022566954418826958394385919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165727579246265683724707830681178044288888290860959645725553240873867446535269178616832405181193460178991711711394214150920724184231500326002658577272721529084682289179623686143 rfl
  have hInt118 : (1574950146013515334285090020731206683703898531293024216101642511439138103278162926839492788976479368194581678255076143703065026655531971881622563545494022566954418826958394385919 : Int) * 1099511627776 ≤ (2346166738337 : Int) * 738087353474877387060173658554748289784546269331362541503009140874177209358783736884236959427059462612086255935908976470880779126463741183640392179972571136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572359774228611703335465827873570245495657978470402895777455900000309762823514558267404554245866002433094544224514762319960054942232240857637733602699849606915317710820376313856 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))))) + ((q11EdgeS000G002082F00LogUp - q11EdgeS000G002082F00LogDown) / q11EdgeS000G002082F00LogDown)) + ((q11EdgeS000G002082F00LogK : Rat) * L2.hi))) = N3.frac (2346166738337) 1099511627776 := root129_rup_cert (2346166738337 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G002082F00LogPositive.lo = N3.frac (2346166738335) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G002082F00LogPositive.hi = N3.frac (2346166738337) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346166738335 : Int) * 1099511627776 = (2346166738335 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))))) + ((q11EdgeS000G002082F00LogK : Rat) * L2.lo))) = q11EdgeS000G002082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346166738337 : Int) * 1099511627776 = (2346166738337 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082F00LogY * q11EdgeS000G002082F00LogP6) / ((1 : Rat) - (q11EdgeS000G002082F00LogY ^ 2))))) + ((q11EdgeS000G002082F00LogUp - q11EdgeS000G002082F00LogDown) / q11EdgeS000G002082F00LogDown)) + ((q11EdgeS000G002082F00LogK : Rat) * L2.hi))) = q11EdgeS000G002082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G002082F00LogValue : QI := ⟨((2346166738335 : Rat) / 1099511627776), ((2346166738337 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082F00LogValue_exact : logI q11EdgeS000G002082F00LogArgument = q11EdgeS000G002082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082F00LogArgument q11EdgeS000G002082F00LogK q11EdgeS000G002082F00LogPositive q11EdgeS000G002082F00LogValue q11EdgeS000G002082F00LogK_exact q11EdgeS000G002082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F00LogArgument = N3.frac (13198730807877483065003249784264978020573641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (13198730807877483065003249784264978020573641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13198730807877483065003249784264978020573640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F00LogPositive.lo = N3.frac (2346166738335) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G002082F00LogPositive.hi = N3.frac (2346166738337) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082F00LogValue.lo = N3.frac (2346166738335) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G002082F00LogValue.hi = N3.frac (2346166738337) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2346166738335 : Int) * 1099511627776 = (2346166738335 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G002082F00LogPositive.lo = q11EdgeS000G002082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2346166738337 : Int) * 1099511627776 = (2346166738337 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082F00LogPositive.hi = q11EdgeS000G002082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082F00AtanMagnitude : Rat := ((3633001607646642241629 : Rat) / 5488780775000000000)
def q11EdgeS000G002082F00AtanReduced : Rat := ((5488780775000000000 : Rat) / 3633001607646642241629)
def q11EdgeS000G002082F00AtanRatio : Rat := ((5488780775000000000 : Rat) / 3633001607646642241629)
def q11EdgeS000G002082F00AtanDown : Rat := ((830577431 : Rat) / 549755813888)
def q11EdgeS000G002082F00AtanUp : Rat := ((1661154863 : Rat) / 1099511627776)
def q11EdgeS000G002082F00AtanIndex : Nat := 0
theorem q11EdgeS000G002082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082F00AtanArgument = q11EdgeS000G002082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082F00AtanArgument = N3.frac (3633001607646642241629) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (3633001607646642241629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633001607646642241629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082F00AtanMagnitude = N3.frac (3633001607646642241629) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633001607646642241629 : Int) * 5488780775000000000 = (3633001607646642241629 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082F00AtanArgument = q11EdgeS000G002082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082F00AtanMagnitude = q11EdgeS000G002082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G002082F00AtanMagnitude = N3.frac (3633001607646642241629) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (3633001607646642241629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3627512826871642241628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (3633001607646642241629 : Int) = (5488780775000000000 : Int) * 1 * (3633001607646642241629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082F00AtanMagnitude) = N3.frac (5488780775000000000) (3633001607646642241629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082F00AtanReduced = N3.frac (5488780775000000000) (3633001607646642241629) := rfl
  have hInt14 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 3633001607646642241629 = (5488780775000000000 : Int) * 3633001607646642241629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082F00AtanMagnitude) = q11EdgeS000G002082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082F00AtanIndex_exact : atIdx q11EdgeS000G002082F00AtanReduced = q11EdgeS000G002082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G002082F00AtanReduced = N3.frac (5488780775000000000) (3633001607646642241629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3633001607646642241629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633001607646642241628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 3633001607646642241629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3589091361446642241628 rfl
  have hBridge13 : q11EdgeS000G002082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082F00AtanIndex]
theorem q11EdgeS000G002082F00AtanRatio_exact : (q11EdgeS000G002082F00AtanReduced - (q11EdgeS000G002082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082F00AtanReduced * ((q11EdgeS000G002082F00AtanIndex : Rat) / 4)) = q11EdgeS000G002082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G002082F00AtanReduced = N3.frac (5488780775000000000) (3633001607646642241629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 3633001607646642241629) * (3633001607646642241629 : Int) = (5488780775000000000 : Int) * 3633001607646642241629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082F00AtanReduced - ((q11EdgeS000G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (3633001607646642241629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3633001607646642241629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082F00AtanReduced * ((q11EdgeS000G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082F00AtanReduced * ((q11EdgeS000G002082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (3633001607646642241629 : Int) = (5488780775000000000 : Int) * 3633001607646642241629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F00AtanReduced - ((q11EdgeS000G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F00AtanReduced * ((q11EdgeS000G002082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (3633001607646642241629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082F00AtanRatio = N3.frac (5488780775000000000) (3633001607646642241629) := rfl
  have hInt35 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3633001607646642241629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 3633001607646642241629 = (5488780775000000000 : Int) * 3633001607646642241629 := rfl
  have hBridge38 : ((q11EdgeS000G002082F00AtanReduced - ((q11EdgeS000G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F00AtanReduced * ((q11EdgeS000G002082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082F00AtanDown_exact : rdn q11EdgeS000G002082F00AtanRatio = q11EdgeS000G002082F00AtanDown := by
  have hBridge1 : q11EdgeS000G002082F00AtanRatio = N3.frac (5488780775000000000) (3633001607646642241629) := rfl
  have hInt2 : 0 < (3633001607646642241629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1661154862 : Int) * 3633001607646642241629 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229828668743407849802 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((1661154862 : Int)+1) * 3633001607646642241629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3403172938903234391826 rfl
  have hBridge5 : (rdn q11EdgeS000G002082F00AtanRatio) = N3.frac (1661154862) 1099511627776 := root129_rdn_cert (1661154862 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1661154862 : Int) * 549755813888 = (830577431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082F00AtanRatio) = q11EdgeS000G002082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082F00AtanUp_exact : rup q11EdgeS000G002082F00AtanRatio = q11EdgeS000G002082F00AtanUp := by
  have hBridge1 : q11EdgeS000G002082F00AtanRatio = N3.frac (5488780775000000000) (3633001607646642241629) := rfl
  have hInt2 : 0 < (3633001607646642241629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1661154863 : Int)-1) * 3633001607646642241629 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229828668743407849801 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (1661154863 : Int) * 3633001607646642241629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3403172938903234391827 rfl
  have hBridge5 : (rup q11EdgeS000G002082F00AtanRatio) = N3.frac (1661154863) 1099511627776 := root129_rup_cert (1661154863 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F00AtanUp = N3.frac (1661154863) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1661154863 : Int) * 1099511627776 = (1661154863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082F00AtanRatio) = q11EdgeS000G002082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082F00AtanH0 : Rat := ((8737782245970417031855265107617286594335182641857533778093894670206634478023032782097325872781850623555415027291397745237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G002082F00AtanH1 : Rat := ((9636959561610678851368715526442832275570043583584876581817785940516678173178841391779501185909243 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G002082F00AtanH2 : Rat := ((19131609681247326724601912581091877315948243424826417595757564034168833717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G002082F00AtanH3 : Rat := ((9043025326742122960924791020556329472262202527519 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G002082F00AtanH4 : Rat := ((3324539795210410251404135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G002082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F00AtanP1 : Rat := ((689858868886559761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G002082F00AtanP2 : Rat := ((475905258981443651061609305824377121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G002082F00AtanP3 : Rat := ((328307463658104002788380580694418349945194716367628081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G002082F00AtanP4 : Rat := ((226485815526194952905105941376244118009104635434379170645019447628248641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G002082F00AtanP5 : Rat := ((156243248517750885041223182824847108407622333834121104358647274689235549632450520013534801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G002082F00AtanP6 : Rat := ((107785790693617280524297187138591368592011383081727631690006894853659474186590149957397433363990397939742561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G002082F00AtanH6_exact : hsum (-q11EdgeS000G002082F00AtanDown ^ 2) 6 0 = q11EdgeS000G002082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge8 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (-689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082F00AtanH5_exact : hsum (-q11EdgeS000G002082F00AtanDown ^ 2) 5 1 = q11EdgeS000G002082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge8 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (-689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-689858868886559761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH6)) = q11EdgeS000G002082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F00AtanDown ^ 2) 5 0 q11EdgeS000G002082F00AtanH6 q11EdgeS000G002082F00AtanH5 q11EdgeS000G002082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c3ab29002f5bbdf7 : q11EdgeS000G002082F00AtanH4 = N3.frac (3324539795210410251404135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanH4_exact : hsum (-q11EdgeS000G002082F00AtanDown ^ 2) 4 2 = q11EdgeS000G002082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge8 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (-689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F00AtanH4 = N3.frac (3324539795210410251404135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c3ab29002f5bbdf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-689858868886559761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-689858868886559761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH5) = N3.frac (-689858868886559761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-689858868886559761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324539795210410251404135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH5)) = N3.frac (3324539795210410251404135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324539795210410251404135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324539795210410251404135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH5)) = q11EdgeS000G002082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F00AtanDown ^ 2) 4 1 q11EdgeS000G002082F00AtanH5 q11EdgeS000G002082F00AtanH4 q11EdgeS000G002082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c03c291d5f198b8a : q11EdgeS000G002082F00AtanH3 = N3.frac (9043025326742122960924791020556329472262202527519) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanH3_exact : hsum (-q11EdgeS000G002082F00AtanDown ^ 2) 3 3 = q11EdgeS000G002082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge8 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (-689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F00AtanH3 = N3.frac (9043025326742122960924791020556329472262202527519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c03c291d5f198b8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F00AtanH4 = N3.frac (3324539795210410251404135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c3ab29002f5bbdf7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-689858868886559761 : Int) * (3324539795210410251404135 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2293463262692208644125982238815979840011735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH4) = N3.frac (-2293463262692208644125982238815979840011735) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2293463262692208644125982238815979840011735 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043025326742122960924791020556329472262202527519 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH4)) = N3.frac (9043025326742122960924791020556329472262202527519) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043025326742122960924791020556329472262202527519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043025326742122960924791020556329472262202527519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH4)) = q11EdgeS000G002082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F00AtanDown ^ 2) 3 2 q11EdgeS000G002082F00AtanH4 q11EdgeS000G002082F00AtanH3 q11EdgeS000G002082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0634802af5974b9d : q11EdgeS000G002082F00AtanH2 = N3.frac (19131609681247326724601912581091877315948243424826417595757564034168833717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanH2_exact : hsum (-q11EdgeS000G002082F00AtanDown ^ 2) 2 4 = q11EdgeS000G002082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge8 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (-689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F00AtanH2 = N3.frac (19131609681247326724601912581091877315948243424826417595757564034168833717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0634802af5974b9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F00AtanH3 = N3.frac (9043025326742122960924791020556329472262202527519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c03c291d5f198b8a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-689858868886559761 : Int) * (9043025326742122960924791020556329472262202527519 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6238411223218833446133828007447649246129205978787030590622840562959 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH3) = N3.frac (-6238411223218833446133828007447649246129205978787030590622840562959) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6238411223218833446133828007447649246129205978787030590622840562959 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131609681247326724601912581091877315948243424826417595757564034168833717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH3)) = N3.frac (19131609681247326724601912581091877315948243424826417595757564034168833717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131609681247326724601912581091877315948243424826417595757564034168833717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131609681247326724601912581091877315948243424826417595757564034168833717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH3)) = q11EdgeS000G002082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F00AtanDown ^ 2) 2 3 q11EdgeS000G002082F00AtanH3 q11EdgeS000G002082F00AtanH2 q11EdgeS000G002082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ac7d6c4cd7d56820 : q11EdgeS000G002082F00AtanH1 = N3.frac (9636959561610678851368715526442832275570043583584876581817785940516678173178841391779501185909243) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanH1_exact : hsum (-q11EdgeS000G002082F00AtanDown ^ 2) 1 5 = q11EdgeS000G002082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge8 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (-689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F00AtanH1 = N3.frac (9636959561610678851368715526442832275570043583584876581817785940516678173178841391779501185909243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac7d6c4cd7d56820
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F00AtanH2 = N3.frac (19131609681247326724601912581091877315948243424826417595757564034168833717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0634802af5974b9d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-689858868886559761 : Int) * (19131609681247326724601912581091877315948243424826417595757564034168833717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-13198110614684436948811939326678985127210641427907591718188524977230245532964769409792261637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH2) = N3.frac (-13198110614684436948811939326678985127210641427907591718188524977230245532964769409792261637) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-13198110614684436948811939326678985127210641427907591718188524977230245532964769409792261637 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636959561610678851368715526442832275570043583584876581817785940516678173178841391779501185909243 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH2)) = N3.frac (9636959561610678851368715526442832275570043583584876581817785940516678173178841391779501185909243) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636959561610678851368715526442832275570043583584876581817785940516678173178841391779501185909243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636959561610678851368715526442832275570043583584876581817785940516678173178841391779501185909243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH2)) = q11EdgeS000G002082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F00AtanDown ^ 2) 1 4 q11EdgeS000G002082F00AtanH2 q11EdgeS000G002082F00AtanH1 q11EdgeS000G002082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87e5605db3f845d8 : q11EdgeS000G002082F00AtanH0 = N3.frac (8737782245970417031855265107617286594335182641857533778093894670206634478023032782097325872781850623555415027291397745237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanH0_exact : hsum (-q11EdgeS000G002082F00AtanDown ^ 2) 0 6 = q11EdgeS000G002082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge8 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (-689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F00AtanH0 = N3.frac (8737782245970417031855265107617286594335182641857533778093894670206634478023032782097325872781850623555415027291397745237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87e5605db3f845d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F00AtanH1 = N3.frac (9636959561610678851368715526442832275570043583584876581817785940516678173178841391779501185909243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac7d6c4cd7d56820
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-689858868886559761 : Int) * (9636959561610678851368715526442832275570043583584876581817785940516678173178841391779501185909243 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6648142022678259734824990561203079300338760883674990318875118896782024188643089901811901428268949862795839041770923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH1) = N3.frac (-6648142022678259734824990561203079300338760883674990318875118896782024188643089901811901428268949862795839041770923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6648142022678259734824990561203079300338760883674990318875118896782024188643089901811901428268949862795839041770923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737782245970417031855265107617286594335182641857533778093894670206634478023032782097325872781850623555415027291397745237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH1)) = N3.frac (8737782245970417031855265107617286594335182641857533778093894670206634478023032782097325872781850623555415027291397745237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737782245970417031855265107617286594335182641857533778093894670206634478023032782097325872781850623555415027291397745237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737782245970417031855265107617286594335182641857533778093894670206634478023032782097325872781850623555415027291397745237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F00AtanDown ^ 2)) * q11EdgeS000G002082F00AtanH1)) = q11EdgeS000G002082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F00AtanDown ^ 2) 0 5 q11EdgeS000G002082F00AtanH1 q11EdgeS000G002082F00AtanH0 q11EdgeS000G002082F00AtanH1_exact hBridge33
theorem q11EdgeS000G002082F00AtanP0_exact : (q11EdgeS000G002082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7419879cf6562f92 : q11EdgeS000G002082F00AtanP1 = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanP1_exact : (q11EdgeS000G002082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G002082F00AtanP1 = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7419879cf6562f92
  have hBridge2 : q11EdgeS000G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge10 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (689858868886559761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F00AtanP0 * (q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (689858868886559761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (689858868886559761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F00AtanP0 * (q11EdgeS000G002082F00AtanDown ^ 2)) = q11EdgeS000G002082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00AtanDown ^ 2) 0 q11EdgeS000G002082F00AtanP0 q11EdgeS000G002082F00AtanP1 q11EdgeS000G002082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21c26c946cbcb3de : q11EdgeS000G002082F00AtanP2 = N3.frac (475905258981443651061609305824377121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanP2_exact : (q11EdgeS000G002082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G002082F00AtanP2 = N3.frac (475905258981443651061609305824377121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21c26c946cbcb3de
  have hBridge2 : q11EdgeS000G002082F00AtanP1 = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7419879cf6562f92
  have hBridge3 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge10 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (689858868886559761 : Int) * (689858868886559761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (475905258981443651061609305824377121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F00AtanP1 * (q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (475905258981443651061609305824377121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475905258981443651061609305824377121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (475905258981443651061609305824377121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F00AtanP1 * (q11EdgeS000G002082F00AtanDown ^ 2)) = q11EdgeS000G002082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00AtanDown ^ 2) 1 q11EdgeS000G002082F00AtanP1 q11EdgeS000G002082F00AtanP2 q11EdgeS000G002082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_945d2ad16eb5b23d : q11EdgeS000G002082F00AtanP3 = N3.frac (328307463658104002788380580694418349945194716367628081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanP3_exact : (q11EdgeS000G002082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G002082F00AtanP3 = N3.frac (328307463658104002788380580694418349945194716367628081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_945d2ad16eb5b23d
  have hBridge2 : q11EdgeS000G002082F00AtanP2 = N3.frac (475905258981443651061609305824377121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21c26c946cbcb3de
  have hBridge3 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge10 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (475905258981443651061609305824377121 : Int) * (689858868886559761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (328307463658104002788380580694418349945194716367628081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F00AtanP2 * (q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (328307463658104002788380580694418349945194716367628081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328307463658104002788380580694418349945194716367628081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (328307463658104002788380580694418349945194716367628081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F00AtanP2 * (q11EdgeS000G002082F00AtanDown ^ 2)) = q11EdgeS000G002082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00AtanDown ^ 2) 2 q11EdgeS000G002082F00AtanP2 q11EdgeS000G002082F00AtanP3 q11EdgeS000G002082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4d1d027d3663ca2 : q11EdgeS000G002082F00AtanP4 = N3.frac (226485815526194952905105941376244118009104635434379170645019447628248641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanP4_exact : (q11EdgeS000G002082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G002082F00AtanP4 = N3.frac (226485815526194952905105941376244118009104635434379170645019447628248641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4d1d027d3663ca2
  have hBridge2 : q11EdgeS000G002082F00AtanP3 = N3.frac (328307463658104002788380580694418349945194716367628081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_945d2ad16eb5b23d
  have hBridge3 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge10 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328307463658104002788380580694418349945194716367628081 : Int) * (689858868886559761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (226485815526194952905105941376244118009104635434379170645019447628248641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F00AtanP3 * (q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (226485815526194952905105941376244118009104635434379170645019447628248641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226485815526194952905105941376244118009104635434379170645019447628248641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (226485815526194952905105941376244118009104635434379170645019447628248641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F00AtanP3 * (q11EdgeS000G002082F00AtanDown ^ 2)) = q11EdgeS000G002082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00AtanDown ^ 2) 3 q11EdgeS000G002082F00AtanP3 q11EdgeS000G002082F00AtanP4 q11EdgeS000G002082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf5bc98522ce756f : q11EdgeS000G002082F00AtanP5 = N3.frac (156243248517750885041223182824847108407622333834121104358647274689235549632450520013534801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanP5_exact : (q11EdgeS000G002082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G002082F00AtanP5 = N3.frac (156243248517750885041223182824847108407622333834121104358647274689235549632450520013534801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf5bc98522ce756f
  have hBridge2 : q11EdgeS000G002082F00AtanP4 = N3.frac (226485815526194952905105941376244118009104635434379170645019447628248641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4d1d027d3663ca2
  have hBridge3 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge10 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226485815526194952905105941376244118009104635434379170645019447628248641 : Int) * (689858868886559761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (156243248517750885041223182824847108407622333834121104358647274689235549632450520013534801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F00AtanP4 * (q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (156243248517750885041223182824847108407622333834121104358647274689235549632450520013534801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156243248517750885041223182824847108407622333834121104358647274689235549632450520013534801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (156243248517750885041223182824847108407622333834121104358647274689235549632450520013534801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F00AtanP4 * (q11EdgeS000G002082F00AtanDown ^ 2)) = q11EdgeS000G002082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00AtanDown ^ 2) 4 q11EdgeS000G002082F00AtanP4 q11EdgeS000G002082F00AtanP5 q11EdgeS000G002082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b4bb8ddc97e853f3 : q11EdgeS000G002082F00AtanP6 = N3.frac (107785790693617280524297187138591368592011383081727631690006894853659474186590149957397433363990397939742561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanP6_exact : (q11EdgeS000G002082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G002082F00AtanP6 = N3.frac (107785790693617280524297187138591368592011383081727631690006894853659474186590149957397433363990397939742561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b4bb8ddc97e853f3
  have hBridge2 : q11EdgeS000G002082F00AtanP5 = N3.frac (156243248517750885041223182824847108407622333834121104358647274689235549632450520013534801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf5bc98522ce756f
  have hBridge3 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (830577431 : Int) * (830577431 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (689858868886559761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F00AtanDown ^ 2) = (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanDown) := pow_two q11EdgeS000G002082F00AtanDown
  have hBridge10 : (q11EdgeS000G002082F00AtanDown ^ 2) = N3.frac (689858868886559761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156243248517750885041223182824847108407622333834121104358647274689235549632450520013534801 : Int) * (689858868886559761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (107785790693617280524297187138591368592011383081727631690006894853659474186590149957397433363990397939742561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F00AtanP5 * (q11EdgeS000G002082F00AtanDown ^ 2)) = N3.frac (107785790693617280524297187138591368592011383081727631690006894853659474186590149957397433363990397939742561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107785790693617280524297187138591368592011383081727631690006894853659474186590149957397433363990397939742561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (107785790693617280524297187138591368592011383081727631690006894853659474186590149957397433363990397939742561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F00AtanP5 * (q11EdgeS000G002082F00AtanDown ^ 2)) = q11EdgeS000G002082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F00AtanDown ^ 2) 5 q11EdgeS000G002082F00AtanP5 q11EdgeS000G002082F00AtanP6 q11EdgeS000G002082F00AtanP5_exact hBridge19
def q11EdgeS000G002082F00AtanSeries : QI := ⟨((28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Rat) / (45045 * 2 ^ 507)), ((28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G002082F00AtanShifted : QI := ⟨((28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Rat) / (45045 * 2 ^ 507)), ((28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G002082F00AtanPositive : QI := ⟨((564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221 : Rat) / (859165191650390625 * 2 ^ 507)), ((564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G002082F00AtanValue : QI := ⟨((1725447672579 : Rat) / 1099511627776), ((1725447672581 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_260884131c931d45 : q11EdgeS000G002082F00AtanSeries.lo = N3.frac (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b7c75ca5fd77734 : q11EdgeS000G002082F00AtanSeries.hi = N3.frac (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanSeries_exact : atser q11EdgeS000G002082F00AtanRatio = q11EdgeS000G002082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082F00AtanRatio q11EdgeS000G002082F00AtanDown q11EdgeS000G002082F00AtanUp q11EdgeS000G002082F00AtanH0 q11EdgeS000G002082F00AtanP6 q11EdgeS000G002082F00AtanSeries
    q11EdgeS000G002082F00AtanDown_exact q11EdgeS000G002082F00AtanUp_exact q11EdgeS000G002082F00AtanH0_exact q11EdgeS000G002082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F00AtanDown = N3.frac (830577431) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082F00AtanUp = N3.frac (1661154863) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082F00AtanH0 = N3.frac (8737782245970417031855265107617286594335182641857533778093894670206634478023032782097325872781850623555415027291397745237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87e5605db3f845d8
  have hBridge7 : q11EdgeS000G002082F00AtanP6 = N3.frac (107785790693617280524297187138591368592011383081727631690006894853659474186590149957397433363990397939742561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b4bb8ddc97e853f3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (830577431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 830577431 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (830577431 : Int) * (8737782245970417031855265107617286594335182641857533778093894670206634478023032782097325872781850623555415027291397745237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (7257404730495519080316991256908704430713655151589823473404951111964818703912396526983179715384982314338404699506484027638139946147 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanH0) = N3.frac (7257404730495519080316991256908704430713655151589823473404951111964818703912396526983179715384982314338404699506484027638139946147) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (830577431 : Int) * (107785790693617280524297187138591368592011383081727631690006894853659474186590149957397433363990397939742561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (89524445132608348955077090774097459883926901682778199370800115099839607018708861401519919649456832629459069116740791 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanP6) = N3.frac (89524445132608348955077090774097459883926901682778199370800115099839607018708861401519919649456832629459069116740791) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (89524445132608348955077090774097459883926901682778199370800115099839607018708861401519919649456832629459069116740791 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (89524445132608348955077090774097459883926901682778199370800115099839607018708861401519919649456832629459069116740791 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanP6) / (13 : Rat)) = N3.frac (89524445132608348955077090774097459883926901682778199370800115099839607018708861401519919649456832629459069116740791) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((7257404730495519080316991256908704430713655151589823473404951111964818703912396526983179715384982314338404699506484027638139946147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (89524445132608348955077090774097459883926901682778199370800115099839607018708861401519919649456832629459069116740791 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanH0) - ((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanP6) / (13 : Rat))) = N3.frac (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((7257404730495519080316991256908704430713655151589823473404951111964818703912396526983179715384982314338404699506484027638139946147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (89524445132608348955077090774097459883926901682778199370800115099839607018708861401519919649456832629459069116740791 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (28514407876790492670050387937837479723120952737870557645279479985660364802442336455480080905002911134244347433779175077939090466521023606371834662868828399 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanH0) + ((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanP6) / (13 : Rat))) = N3.frac (28514407876790492670050387937837479723120952737870557645279479985660364802442336455480080905002911134244347433779175077939090466521023606371834662868828399) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1661154863 : Int) * 549755813888 - (830577431 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G002082F00AtanUp - q11EdgeS000G002082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((28514407876790492670050387937837479723120952737870557645279479985660364802442336455480080905002911134244347433779175077939090466521023606371834662868828399 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanH0) + ((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F00AtanUp - q11EdgeS000G002082F00AtanDown)) = N3.frac (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082F00AtanSeries.lo = N3.frac (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_260884131c931d45
  have hBridge52 : q11EdgeS000G002082F00AtanSeries.hi = N3.frac (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b7c75ca5fd77734
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanH0) - ((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanP6) / (13 : Rat))) = q11EdgeS000G002082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanH0) + ((q11EdgeS000G002082F00AtanDown * q11EdgeS000G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F00AtanUp - q11EdgeS000G002082F00AtanDown)) = q11EdgeS000G002082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cfe9a4fa44950508 : q11EdgeS000G002082F00AtanShifted.lo = N3.frac (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa76e5986e37c792 : q11EdgeS000G002082F00AtanShifted.hi = N3.frac (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanShifted_exact : atanS q11EdgeS000G002082F00AtanReduced = q11EdgeS000G002082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082F00AtanReduced q11EdgeS000G002082F00AtanRatio q11EdgeS000G002082F00AtanIndex q11EdgeS000G002082F00AtanSeries q11EdgeS000G002082F00AtanShifted
    q11EdgeS000G002082F00AtanIndex_exact q11EdgeS000G002082F00AtanRatio_exact q11EdgeS000G002082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F00AtanSeries.lo = N3.frac (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_260884131c931d45
  have hBridge5 : q11EdgeS000G002082F00AtanSeries.hi = N3.frac (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b7c75ca5fd77734
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082F00AtanSeries.lo) = N3.frac (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082F00AtanSeries.hi) = N3.frac (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082F00AtanShifted.lo = N3.frac (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfe9a4fa44950508
  have hBridge17 : q11EdgeS000G002082F00AtanShifted.hi = N3.frac (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa76e5986e37c792
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082F00AtanSeries.lo) = q11EdgeS000G002082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082F00AtanSeries.hi) = q11EdgeS000G002082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8d387cf3d3347cd7 : q11EdgeS000G002082F00AtanPositive.lo = N3.frac (564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0b2418bcfa64239 : q11EdgeS000G002082F00AtanPositive.hi = N3.frac (564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F00AtanPositive_exact : atanP q11EdgeS000G002082F00AtanMagnitude = q11EdgeS000G002082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082F00AtanMagnitude q11EdgeS000G002082F00AtanReduced q11EdgeS000G002082F00AtanShifted q11EdgeS000G002082F00AtanPositive
    q11EdgeS000G002082F00AtanReduced_exact q11EdgeS000G002082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F00AtanMagnitude = N3.frac (3633001607646642241629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (3633001607646642241629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3627512826871642241628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082F00AtanShifted.lo = N3.frac (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfe9a4fa44950508
  have hBridge24 : q11EdgeS000G002082F00AtanShifted.hi = N3.frac (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa76e5986e37c792
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (28514407893955917895756426763836508924296877572153468208797988956662650599112852809866841446789921438503990480763355267436619925545126885726514937725010159 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F00AtanShifted.hi) = N3.frac (564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (28514407876790492670050387937837479102716547968894699386595240921164967806828907793827159265358113492355870794126765565406047295785173484220485683855146769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F00AtanShifted.lo) = N3.frac (564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082F00AtanPositive.lo = N3.frac (564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d387cf3d3347cd7
  have hBridge46 : q11EdgeS000G002082F00AtanPositive.hi = N3.frac (564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0b2418bcfa64239
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F00AtanShifted.hi) = q11EdgeS000G002082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F00AtanShifted.lo) = q11EdgeS000G002082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082F00AtanValue_exact : atanI q11EdgeS000G002082F00AtanArgument = q11EdgeS000G002082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082F00AtanArgument q11EdgeS000G002082F00AtanMagnitude q11EdgeS000G002082F00AtanPositive q11EdgeS000G002082F00AtanValue
    q11EdgeS000G002082F00AtanMagnitude_exact q11EdgeS000G002082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F00AtanArgument = N3.frac (3633001607646642241629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (3633001607646642241629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633001607646642241629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F00AtanPositive.lo = N3.frac (564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d387cf3d3347cd7
  have hBridge10 : q11EdgeS000G002082F00AtanPositive.hi = N3.frac (564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0b2418bcfa64239
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725447672579 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 254587922005810001402479314554487025249820379622138926704225907282035687111708242651625938291653477308662463259556159692103513466994299026751552060877905742201263275114496 rfl
  have hInt13 : (564919338312825778054612034166409941023738424763883829610587375434575792441507439852316832954579656380928847251825115310242782132395018677432371391199152342694486565726221 : Int) * 1099511627776 < ((1725447672579 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105397136423588705957735846318557905930840364918900754551327949348555980024640793785671184044333712044027211268095069308409648938057965451000360842597294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G002082F00AtanPositive.lo) = N3.frac (1725447672579) 1099511627776 := root129_rdn_cert (1725447672579 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725447672581 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 254587923984848789246212541078012625516069658431471583737785645146993700279817595131213072888778976613675173145127924226481042622499580843578868449494847210190240871350271 rfl
  have hInt17 : (564919338313153182559770915582404877481635927143018241599067483280882860102703955034976163402181411327713189760604290409953285799637766121139199540982856799200372595087347 : Int) * 1099511627776 ≤ (1725447672581 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 105397134444549918114002619795032305664591086109568097517768211483597966856531441306084049447208212739014501382523304774032119782552683634173044453980352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G002082F00AtanPositive.hi) = N3.frac (1725447672581) 1099511627776 := root129_rup_cert (1725447672581 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082F00AtanValue.lo = N3.frac (1725447672579) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082F00AtanValue.hi = N3.frac (1725447672581) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725447672579 : Int) * 1099511627776 = (1725447672579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082F00AtanPositive.lo) = q11EdgeS000G002082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725447672581 : Int) * 1099511627776 = (1725447672581 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082F00AtanPositive.hi) = q11EdgeS000G002082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082F00 : EV := ⟨⟨((221404672969 : Rat) / 1099511627776), ((221404672973 : Rat) / 1099511627776)⟩, ⟨((2346166738335 : Rat) / 2199023255552), ((2346166738337 : Rat) / 2199023255552)⟩, ⟨((1725447672579 : Rat) / 1099511627776), ((1725447672581 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082F00AtU_exact : edge q11EdgeS000G002082F00U q11EdgeS000G002082Y = q11EdgeS000G002082F00 := by
  refine q11Edge082_exact q11EdgeS000G002082F00U q11EdgeS000G002082Y q11EdgeS000G002082F00LogArgument q11EdgeS000G002082F00AtanArgument q11EdgeS000G002082F00LogValue q11EdgeS000G002082F00AtanValue q11EdgeS000G002082F00
    q11EdgeS000G002082F00LogArgument_exact q11EdgeS000G002082F00AtanArgument_exact q11EdgeS000G002082F00LogValue_exact q11EdgeS000G002082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F00U = N3.frac (3633001607646642241629) (1250004595902350605000) := rfl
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
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (3633001607646642241629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633001607646642241629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082F00LogValue.lo = N3.frac (2346166738335) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G002082F00LogValue.hi = N3.frac (2346166738337) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2346166738335 : Int) * (2199023255552 : Int) = (2346166738335 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.lo) = N3.frac (2346166738335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2346166738337 : Int) * (2199023255552 : Int) = (2346166738337 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.hi) = N3.frac (2346166738337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082F00AtanValue.lo = N3.frac (1725447672579) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082F00AtanValue.hi = N3.frac (1725447672581) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2346166738335 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147143482783 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.lo) - (1 : Rat)) = N3.frac (147143482783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633001607646642241629 : Int) * (147143482783 : Int) * (2748789175936149226496416808960000 : Int) = (534572509505365023828897287373507 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.lo) - (1 : Rat))) = N3.frac (534572509505365023828897287373507) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1725447672579 : Int) * (4294983087400233166400651264 : Int) = (29595637542250343339765625 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082F00AtanValue.lo) = N3.frac (29595637542250343339765625) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((534572509505365023828897287373507 : Int) * 4294983087400233166400651264 + (29595637542250343339765625 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (553513717532405243566347287373507 : Int) * 2748789175936149226496416808960000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F00AtanValue.lo)) = N3.frac (553513717532405243566347287373507) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2346166738337 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147143482785 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.hi) - (1 : Rat)) = N3.frac (147143482785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633001607646642241629 : Int) * (147143482785 : Int) * (549757835187229845299283361792000 : Int) = (106914501902526205408838114371353 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.hi) - (1 : Rat))) = N3.frac (106914501902526205408838114371353) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1725447672581 : Int) * (4294983087400233166400651264 : Int) = (29595637542284648219609375 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082F00AtanValue.hi) = N3.frac (29595637542284648219609375) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((106914501902526205408838114371353 : Int) * 4294983087400233166400651264 + (29595637542284648219609375 : Int) * 549757835187229845299283361792000) * (549757835187229845299283361792000 : Int) = (110702743507938640380948114371353 : Int) * 549757835187229845299283361792000 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F00AtanValue.hi)) = N3.frac (110702743507938640380948114371353) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (221404672969 : Int) * 2748789175936149226496416808960000 ≤ (553513717532405243566347287373507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1529835464490784156463384265490432 rfl
  have hInt80 : (553513717532405243566347287373507 : Int) * 1099511627776 < ((221404672969 : Int)+1) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218953711445365070033032543469567 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F00AtanValue.lo))) = N3.frac (221404672969) 1099511627776 := root129_rdn_cert (221404672969 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549757835187229845299283361792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((221404672973 : Int)-1) * 549757835187229845299283361792000 < (110702743507938640380948114371353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259332574498561787125636087676927 rfl
  have hInt84 : (110702743507938640380948114371353 : Int) * 1099511627776 ≤ (221404672973 : Int) * 549757835187229845299283361792000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290425260688668058173647274115072 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F00AtanValue.hi))) = N3.frac (221404672973) 1099511627776 := root129_rup_cert (221404672973 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082F00.g.lo = N3.frac (221404672969) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (221404672969 : Int) * 1099511627776 = (221404672969 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F00AtanValue.lo))) = q11EdgeS000G002082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082F00.g.hi = N3.frac (221404672973) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (221404672973 : Int) * 1099511627776 = (221404672973 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F00AtanValue.hi))) = q11EdgeS000G002082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082F00.l.lo = N3.frac (2346166738335) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2346166738335 : Int) * 2199023255552 = (2346166738335 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.lo) = q11EdgeS000G002082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082F00.l.hi = N3.frac (2346166738337) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2346166738337 : Int) * 2199023255552 = (2346166738337 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F00LogValue.hi) = q11EdgeS000G002082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082F00.a.lo = N3.frac (1725447672579) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725447672579 : Int) * 1099511627776 = (1725447672579 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082F00AtanValue.lo = q11EdgeS000G002082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082F00.a.hi = N3.frac (1725447672581) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725447672581 : Int) * 1099511627776 = (1725447672581 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082F00AtanValue.hi = q11EdgeS000G002082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082F00_exact : edge (q11EdgeS000G002082X + frequencyEdge 0) q11EdgeS000G002082Y = q11EdgeS000G002082F00 := by
  rw [q11EdgeS000G002082F00U_exact]
  exact q11EdgeS000G002082F00AtU_exact

end Li2Lean.P0.Q11Data
end
