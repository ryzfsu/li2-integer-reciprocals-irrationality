/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G039.Coordinates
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
def q11EdgeS000G039082P05U : Rat := ((3826146097626561157213 : Rat) / 2502296042112211122500)
def q11EdgeS000G039082P05LogArgument : Rat := ((14669495646484578330552850579050093701927369 : Rat) / 6261485482370436659412845626012710006250000)
def q11EdgeS000G039082P05AtanArgument : Rat := ((3826146097626561157213 : Rat) / 173498374925000000000)
theorem q11EdgeS000G039082P05U_exact : q11EdgeS000G039082X - pinnedEdge 5 = q11EdgeS000G039082P05U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 32 - (28 : Int) * 5004592084224422245000) * (2502296042112211122500 : Int) = (3826146097626561157213 : Int) * 5004592084224422245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G039082X - pinnedEdge 5) = N3.frac (3826146097626561157213) (2502296042112211122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082P05U = N3.frac (3826146097626561157213) (2502296042112211122500) := rfl
  have hInt9 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3826146097626561157213 : Int) * 2502296042112211122500 = (3826146097626561157213 : Int) * 2502296042112211122500 := rfl
  have hBridge12 : (q11EdgeS000G039082X - pinnedEdge 5) = q11EdgeS000G039082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082P05LogArgument_exact : q11EdgeS000G039082P05U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082P05LogArgument := by
  have hBridge1 : q11EdgeS000G039082P05U = N3.frac (3826146097626561157213) (2502296042112211122500) := rfl
  have hInt2 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3826146097626561157213 : Int) * (3826146097626561157213 : Int) * (6261485482370436659412845626012710006250000 : Int) = (14639393960382962461797225579050093701927369 : Int) * 2502296042112211122500 * 2502296042112211122500 := rfl
  have hBridge6 : (q11EdgeS000G039082P05U * q11EdgeS000G039082P05U) = N3.frac (14639393960382962461797225579050093701927369) (6261485482370436659412845626012710006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05U ^ 2) = (q11EdgeS000G039082P05U * q11EdgeS000G039082P05U) := pow_two q11EdgeS000G039082P05U
  have hBridge8 : (q11EdgeS000G039082P05U ^ 2) = N3.frac (14639393960382962461797225579050093701927369) (6261485482370436659412845626012710006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14639393960382962461797225579050093701927369 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 6261485482370436659412845626012710006250000) * (6261485482370436659412845626012710006250000 : Int) = (14669495646484578330552850579050093701927369 : Int) * 6261485482370436659412845626012710006250000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082P05U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (14669495646484578330552850579050093701927369) (6261485482370436659412845626012710006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082P05LogArgument = N3.frac (14669495646484578330552850579050093701927369) (6261485482370436659412845626012710006250000) := rfl
  have hInt23 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14669495646484578330552850579050093701927369 : Int) * 6261485482370436659412845626012710006250000 = (14669495646484578330552850579050093701927369 : Int) * 6261485482370436659412845626012710006250000 := rfl
  have hBridge26 : ((q11EdgeS000G039082P05U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082P05AtanArgument_exact : q11EdgeS000G039082P05U / q11EdgeS000G039082Y = q11EdgeS000G039082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G039082P05U = N3.frac (3826146097626561157213) (2502296042112211122500) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3826146097626561157213 : Int) * 1000918416844884449 * (173498374925000000000 : Int) = (3826146097626561157213 : Int) * 2502296042112211122500 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082P05U / q11EdgeS000G039082Y) = N3.frac (3826146097626561157213) (173498374925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082P05AtanArgument = N3.frac (3826146097626561157213) (173498374925000000000) := rfl
  have hInt10 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3826146097626561157213 : Int) * 173498374925000000000 = (3826146097626561157213 : Int) * 173498374925000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082P05U / q11EdgeS000G039082Y) = q11EdgeS000G039082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082P05LogK : Int := 1
def q11EdgeS000G039082P05LogDown : Rat := ((643987799793 : Rat) / 549755813888)
def q11EdgeS000G039082P05LogUp : Rat := ((1287975599587 : Rat) / 1099511627776)
def q11EdgeS000G039082P05LogY : Rat := ((94231985905 : Rat) / 1193743613681)
theorem q11EdgeS000G039082P05LogK_exact : logRed q11EdgeS000G039082P05LogArgument = q11EdgeS000G039082P05LogK := by
  have hBridge1 : q11EdgeS000G039082P05LogArgument = N3.frac (14669495646484578330552850579050093701927369) (6261485482370436659412845626012710006250000) := rfl
  have hInt2 : (6261485482370436659412845626012710006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-170309672493388016654143266195122479407271 : Int) * 14669495646484578330552850579050093701927369 + (399003879547470647100040400392653030151266 : Int) * 6261485482370436659412845626012710006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082P05LogArgument.num = (14669495646484578330552850579050093701927369 : Int) ∧ q11EdgeS000G039082P05LogArgument.den = (6261485482370436659412845626012710006250000 : Nat) := N3.canonical hInt2 (-170309672493388016654143266195122479407271) (399003879547470647100040400392653030151266) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14669495646484578330552850579050093701927369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14669495646484578330552850579050093701927369 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14669495646484578330552850579050093701927369 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6261485482370436659412845626012710006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6261485482370436659412845626012710006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6261485482370436659412845626012710006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12522970964740873318825691252025420012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14669495646484578330552850579050093701927369 : Int) * 1 * (12522970964740873318825691252025420012500000 : Int) = (14669495646484578330552850579050093701927369 : Int) * 6261485482370436659412845626012710006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082P05LogArgument / pow2z (1 : Int)) = N3.frac (14669495646484578330552850579050093701927369) (12522970964740873318825691252025420012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12522970964740873318825691252025420012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12522970964740873318825691252025420012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14669495646484578330552850579050093701927369 : Int) * 3 ≤ (4 : Int) * 12522970964740873318825691252025420012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6083396919509758283644213270951398944217893 rfl
  have hBridge42 : (q11EdgeS000G039082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12522970964740873318825691252025420012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12522970964740873318825691252025420012499999 rfl
  have hInt45 : (2 : Int) * 12522970964740873318825691252025420012500000 ≤ (14669495646484578330552850579050093701927369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18962545009971988354007169233099441080782107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G039082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G039082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14669495646484578330552850579050093701927369 : Int) - (Nat.log2 6261485482370436659412845626012710006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G039082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G039082P05LogDown_exact : rdn (q11EdgeS000G039082P05LogArgument / pow2z q11EdgeS000G039082P05LogK) = q11EdgeS000G039082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P05LogArgument = N3.frac (14669495646484578330552850579050093701927369) (6261485482370436659412845626012710006250000) := rfl
  have hInt10 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12522970964740873318825691252025420012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14669495646484578330552850579050093701927369 : Int) * 1 * (12522970964740873318825691252025420012500000 : Int) = (14669495646484578330552850579050093701927369 : Int) * 6261485482370436659412845626012710006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P05LogArgument / pow2z q11EdgeS000G039082P05LogK) = N3.frac (14669495646484578330552850579050093701927369) (12522970964740873318825691252025420012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12522970964740873318825691252025420012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287975599586 : Int) * 12522970964740873318825691252025420012500000 ≤ (14669495646484578330552850579050093701927369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9008994371351902419917312538316122890001344 rfl
  have hInt18 : (14669495646484578330552850579050093701927369 : Int) * 1099511627776 < ((1287975599586 : Int)+1) * 12522970964740873318825691252025420012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3513976593388970898908378713709297122498655 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082P05LogArgument / pow2z q11EdgeS000G039082P05LogK)) = N3.frac (1287975599586) 1099511627776 := root129_rdn_cert (1287975599586 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P05LogDown = N3.frac (643987799793) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287975599586 : Int) * 549755813888 = (643987799793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082P05LogArgument / pow2z q11EdgeS000G039082P05LogK)) = q11EdgeS000G039082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P05LogUp_exact : rup (q11EdgeS000G039082P05LogArgument / pow2z q11EdgeS000G039082P05LogK) = q11EdgeS000G039082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P05LogArgument = N3.frac (14669495646484578330552850579050093701927369) (6261485482370436659412845626012710006250000) := rfl
  have hInt10 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12522970964740873318825691252025420012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14669495646484578330552850579050093701927369 : Int) * 1 * (12522970964740873318825691252025420012500000 : Int) = (14669495646484578330552850579050093701927369 : Int) * 6261485482370436659412845626012710006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P05LogArgument / pow2z q11EdgeS000G039082P05LogK) = N3.frac (14669495646484578330552850579050093701927369) (12522970964740873318825691252025420012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12522970964740873318825691252025420012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287975599587 : Int)-1) * 12522970964740873318825691252025420012500000 < (14669495646484578330552850579050093701927369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9008994371351902419917312538316122890001343 rfl
  have hInt18 : (14669495646484578330552850579050093701927369 : Int) * 1099511627776 ≤ (1287975599587 : Int) * 12522970964740873318825691252025420012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3513976593388970898908378713709297122498656 rfl
  have hBridge19 : (rup (q11EdgeS000G039082P05LogArgument / pow2z q11EdgeS000G039082P05LogK)) = N3.frac (1287975599587) 1099511627776 := root129_rup_cert (1287975599587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P05LogUp = N3.frac (1287975599587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287975599587 : Int) * 1099511627776 = (1287975599587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082P05LogArgument / pow2z q11EdgeS000G039082P05LogK)) = q11EdgeS000G039082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P05LogY_exact : logCoordinate q11EdgeS000G039082P05LogDown = q11EdgeS000G039082P05LogY := by
  have hBridge1 : q11EdgeS000G039082P05LogDown = N3.frac (643987799793) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((643987799793 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94231985905 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082P05LogDown - (1 : Rat)) = N3.frac (94231985905) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((643987799793 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1193743613681 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082P05LogDown + (1 : Rat)) = N3.frac (1193743613681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94231985905 : Int) * 549755813888 * (1193743613681 : Int) = (94231985905 : Int) * 549755813888 * (1193743613681 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082P05LogDown - (1 : Rat)) / (q11EdgeS000G039082P05LogDown + (1 : Rat))) = N3.frac (94231985905) (1193743613681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082P05LogDown = ((q11EdgeS000G039082P05LogDown - (1 : Rat)) / (q11EdgeS000G039082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082P05LogDown = N3.frac (94231985905) (1193743613681) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt23 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94231985905 : Int) * 1193743613681 = (94231985905 : Int) * 1193743613681 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082P05LogDown = q11EdgeS000G039082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082P05LogH0 : Rat := ((4080828619068383684933020443057934853481038885408136130244613374417433797352708883118804620860882096456682755566697451663868 : Rat) / 4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093)
def q11EdgeS000G039082P05LogH1 : Rat := ((956155203772907186540679237986531917406535468619820217641034966887465639388428984531679954829021511 : Rat) / 2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213)
def q11EdgeS000G039082P05LogH2 : Rat := ((2014362753281069808477575495232080659564500859023367870047327549153150215008 : Rat) / 10026967473616949057529687487231983331615434320647683516616875371837280250665)
def q11EdgeS000G039082P05LogH3 : Rat := ((202017899734052574903224863677652437951144113087279 : Rat) / 1407270161612045652307177176144022730161646395604853)
def q11EdgeS000G039082P05LogH4 : Rat := ((15755178971754299342088596 : Rat) / 141077357705213084466606339)
def q11EdgeS000G039082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P05LogP1 : Rat := ((8879667167600118669025 : Rat) / 1425023815204172570369761)
def q11EdgeS000G039082P05LogP2 : Rat := ((78848489007355513972650207221262337494450625 : Rat) / 2030692873899055775335032000207825007448263197121)
def q11EdgeS000G039082P05LogP3 : Rat := ((700148339053493629197078315518651115152660657172659437398579390625 : Rat) / 2893785706671558169561237370052520442024656369595291058186688419000658081)
def q11EdgeS000G039082P05LogP4 : Rat := ((6217084218743063325177815915668700401476758939977453779610795508566920881702670562890625 : Rat) / 4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641)
def q11EdgeS000G039082P05LogP5 : Rat := ((55205638615377613724151715544290401463320456800677235766600074341901240858664523398187177558599344431650390625 : Rat) / 5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801)
def q11EdgeS000G039082P05LogP6 : Rat := ((490207696679365872261694140891277513216705374216666298693274187800407742972770081338683649808199876351738236779096686880996337890625 : Rat) / 8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561)
theorem q11EdgeS000G039082P05LogH6_exact : hsum (q11EdgeS000G039082P05LogY ^ 2) 6 0 = q11EdgeS000G039082P05LogH6 := by
  have hBridge1 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt2 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge6 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge8 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082P05LogH5_exact : hsum (q11EdgeS000G039082P05LogY ^ 2) 5 1 = q11EdgeS000G039082P05LogH5 := by
  have hBridge1 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt2 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge6 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge8 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8879667167600118669025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1425023815204172570369761 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH6)) = q11EdgeS000G039082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 5 0 q11EdgeS000G039082P05LogH6 q11EdgeS000G039082P05LogH5 q11EdgeS000G039082P05LogH6_exact hBridge32
theorem q11EdgeS000G039082P05LogH4_exact : hsum (q11EdgeS000G039082P05LogY ^ 2) 4 2 = q11EdgeS000G039082P05LogH4 := by
  have hBridge1 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt2 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge6 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge8 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P05LogH4 = N3.frac (15755178971754299342088596) (141077357705213084466606339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15675261967245898274067371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8879667167600118669025 : Int) * (1 : Int) * (15675261967245898274067371 : Int) = (8879667167600118669025 : Int) * 1425023815204172570369761 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH5) = N3.frac (8879667167600118669025) (15675261967245898274067371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15675261967245898274067371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141077357705213084466606339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15675261967245898274067371 + (8879667167600118669025 : Int) * 9) * (141077357705213084466606339 : Int) = (15755178971754299342088596 : Int) * 9 * 15675261967245898274067371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH5)) = N3.frac (15755178971754299342088596) (141077357705213084466606339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141077357705213084466606339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141077357705213084466606339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15755178971754299342088596 : Int) * 141077357705213084466606339 = (15755178971754299342088596 : Int) * 141077357705213084466606339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH5)) = q11EdgeS000G039082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 4 1 q11EdgeS000G039082P05LogH5 q11EdgeS000G039082P05LogH4 q11EdgeS000G039082P05LogH5_exact hBridge32
theorem q11EdgeS000G039082P05LogH3_exact : hsum (q11EdgeS000G039082P05LogY ^ 2) 3 3 = q11EdgeS000G039082P05LogH3 := by
  have hBridge1 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt2 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge6 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge8 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P05LogH3 = N3.frac (202017899734052574903224863677652437951144113087279) (1407270161612045652307177176144022730161646395604853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P05LogH4 = N3.frac (15755178971754299342088596) (141077357705213084466606339) := rfl
  have hInt19 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141077357705213084466606339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201038594516006521758168168020574675737378056514979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8879667167600118669025 : Int) * (15755178971754299342088596 : Int) * (201038594516006521758168168020574675737378056514979 : Int) = (139900745435150449293813665296823173395150938900 : Int) * 1425023815204172570369761 * 141077357705213084466606339 := rfl
  have hBridge23 : ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH4) = N3.frac (139900745435150449293813665296823173395150938900) (201038594516006521758168168020574675737378056514979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201038594516006521758168168020574675737378056514979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1407270161612045652307177176144022730161646395604853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201038594516006521758168168020574675737378056514979 + (139900745435150449293813665296823173395150938900 : Int) * 7) * (1407270161612045652307177176144022730161646395604853 : Int) = (202017899734052574903224863677652437951144113087279 : Int) * 7 * 201038594516006521758168168020574675737378056514979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH4)) = N3.frac (202017899734052574903224863677652437951144113087279) (1407270161612045652307177176144022730161646395604853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1407270161612045652307177176144022730161646395604853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1407270161612045652307177176144022730161646395604853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202017899734052574903224863677652437951144113087279 : Int) * 1407270161612045652307177176144022730161646395604853 = (202017899734052574903224863677652437951144113087279 : Int) * 1407270161612045652307177176144022730161646395604853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH4)) = q11EdgeS000G039082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 3 2 q11EdgeS000G039082P05LogH4 q11EdgeS000G039082P05LogH3 q11EdgeS000G039082P05LogH4_exact hBridge32
theorem q11EdgeS000G039082P05LogH2_exact : hsum (q11EdgeS000G039082P05LogY ^ 2) 2 4 = q11EdgeS000G039082P05LogH2 := by
  have hBridge1 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt2 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge6 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge8 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P05LogH2 = N3.frac (2014362753281069808477575495232080659564500859023367870047327549153150215008) (10026967473616949057529687487231983331615434320647683516616875371837280250665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P05LogH3 = N3.frac (202017899734052574903224863677652437951144113087279) (1407270161612045652307177176144022730161646395604853) := rfl
  have hInt19 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1407270161612045652307177176144022730161646395604853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2005393494723389811505937497446396666323086864129536703323375074367456050133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8879667167600118669025 : Int) * (202017899734052574903224863677652437951144113087279 : Int) * (2005393494723389811505937497446396666323086864129536703323375074367456050133 : Int) = (1793851711535999394327599557136798648282798978766233344790494957138832975 : Int) * 1425023815204172570369761 * 1407270161612045652307177176144022730161646395604853 := rfl
  have hBridge23 : ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH3) = N3.frac (1793851711535999394327599557136798648282798978766233344790494957138832975) (2005393494723389811505937497446396666323086864129536703323375074367456050133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2005393494723389811505937497446396666323086864129536703323375074367456050133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10026967473616949057529687487231983331615434320647683516616875371837280250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2005393494723389811505937497446396666323086864129536703323375074367456050133 + (1793851711535999394327599557136798648282798978766233344790494957138832975 : Int) * 5) * (10026967473616949057529687487231983331615434320647683516616875371837280250665 : Int) = (2014362753281069808477575495232080659564500859023367870047327549153150215008 : Int) * 5 * 2005393494723389811505937497446396666323086864129536703323375074367456050133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH3)) = N3.frac (2014362753281069808477575495232080659564500859023367870047327549153150215008) (10026967473616949057529687487231983331615434320647683516616875371837280250665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10026967473616949057529687487231983331615434320647683516616875371837280250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10026967473616949057529687487231983331615434320647683516616875371837280250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2014362753281069808477575495232080659564500859023367870047327549153150215008 : Int) * 10026967473616949057529687487231983331615434320647683516616875371837280250665 = (2014362753281069808477575495232080659564500859023367870047327549153150215008 : Int) * 10026967473616949057529687487231983331615434320647683516616875371837280250665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH3)) = q11EdgeS000G039082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 2 3 q11EdgeS000G039082P05LogH3 q11EdgeS000G039082P05LogH2 q11EdgeS000G039082P05LogH3_exact hBridge32
theorem q11EdgeS000G039082P05LogH1_exact : hsum (q11EdgeS000G039082P05LogY ^ 2) 1 5 = q11EdgeS000G039082P05LogH1 := by
  have hBridge1 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt2 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge6 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge8 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P05LogH1 = N3.frac (956155203772907186540679237986531917406535468619820217641034966887465639388428984531679954829021511) (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P05LogH2 = N3.frac (2014362753281069808477575495232080659564500859023367870047327549153150215008) (10026967473616949057529687487231983331615434320647683516616875371837280250665) := rfl
  have hInt19 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10026967473616949057529687487231983331615434320647683516616875371837280250665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8879667167600118669025 : Int) * (2014362753281069808477575495232080659564500859023367870047327549153150215008 : Int) * (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 : Int) = (3577374160789298759081175089193549189117646855102477550615509972371111598276306403050498707945440 : Int) * 1425023815204172570369761 * 10026967473616949057529687487231983331615434320647683516616875371837280250665 := rfl
  have hBridge23 : ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH2) = N3.frac (3577374160789298759081175089193549189117646855102477550615509972371111598276306403050498707945440) (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 + (3577374160789298759081175089193549189117646855102477550615509972371111598276306403050498707945440 : Int) * 3) * (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 : Int) = (956155203772907186540679237986531917406535468619820217641034966887465639388428984531679954829021511 : Int) * 3 * 2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH2)) = N3.frac (956155203772907186540679237986531917406535468619820217641034966887465639388428984531679954829021511) (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (956155203772907186540679237986531917406535468619820217641034966887465639388428984531679954829021511 : Int) * 2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 = (956155203772907186540679237986531917406535468619820217641034966887465639388428984531679954829021511 : Int) * 2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH2)) = q11EdgeS000G039082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 1 4 q11EdgeS000G039082P05LogH2 q11EdgeS000G039082P05LogH1 q11EdgeS000G039082P05LogH2_exact hBridge32
theorem q11EdgeS000G039082P05LogH0_exact : hsum (q11EdgeS000G039082P05LogY ^ 2) 0 6 = q11EdgeS000G039082P05LogH0 := by
  have hBridge1 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt2 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge6 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge8 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P05LogH0 = N3.frac (4080828619068383684933020443057934853481038885408136130244613374417433797352708883118804620860882096456682755566697451663868) (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P05LogH1 = N3.frac (956155203772907186540679237986531917406535468619820217641034966887465639388428984531679954829021511) (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213) := rfl
  have hInt19 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8879667167600118669025 : Int) * (956155203772907186540679237986531917406535468619820217641034966887465639388428984531679954829021511 : Int) * (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 : Int) = (8490339970072285056733138458569236473512297547074067687294473550115084551470085640122313983430189497402693847624414396775 : Int) * 1425023815204172570369761 * 2857733488836353663344794188692015104652253465294153220271258370745283583370458034385888368363228213 := rfl
  have hBridge23 : ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH1) = N3.frac (8490339970072285056733138458569236473512297547074067687294473550115084551470085640122313983430189497402693847624414396775) (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 + (8490339970072285056733138458569236473512297547074067687294473550115084551470085640122313983430189497402693847624414396775 : Int) * 1) * (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 : Int) = (4080828619068383684933020443057934853481038885408136130244613374417433797352708883118804620860882096456682755566697451663868 : Int) * 1 * 4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH1)) = N3.frac (4080828619068383684933020443057934853481038885408136130244613374417433797352708883118804620860882096456682755566697451663868) (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4080828619068383684933020443057934853481038885408136130244613374417433797352708883118804620860882096456682755566697451663868 : Int) * 4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 = (4080828619068383684933020443057934853481038885408136130244613374417433797352708883118804620860882096456682755566697451663868 : Int) * 4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P05LogY ^ 2) * q11EdgeS000G039082P05LogH1)) = q11EdgeS000G039082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 0 5 q11EdgeS000G039082P05LogH1 q11EdgeS000G039082P05LogH0 q11EdgeS000G039082P05LogH1_exact hBridge32
theorem q11EdgeS000G039082P05LogP0_exact : (q11EdgeS000G039082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P05LogP0 := by
  have hBridge1 : q11EdgeS000G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082P05LogP1_exact : (q11EdgeS000G039082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P05LogP1 := by
  have hBridge1 : q11EdgeS000G039082P05LogP1 = N3.frac (8879667167600118669025) (1425023815204172570369761) := rfl
  have hBridge2 : q11EdgeS000G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt4 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge8 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge10 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8879667167600118669025 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1 * 1425023815204172570369761 := rfl
  have hBridge15 : (q11EdgeS000G039082P05LogP0 * (q11EdgeS000G039082P05LogY ^ 2)) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8879667167600118669025 : Int) * 1425023815204172570369761 = (8879667167600118669025 : Int) * 1425023815204172570369761 := rfl
  have hBridge19 : (q11EdgeS000G039082P05LogP0 * (q11EdgeS000G039082P05LogY ^ 2)) = q11EdgeS000G039082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 0 q11EdgeS000G039082P05LogP0 q11EdgeS000G039082P05LogP1 q11EdgeS000G039082P05LogP0_exact hBridge19
theorem q11EdgeS000G039082P05LogP2_exact : (q11EdgeS000G039082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P05LogP2 := by
  have hBridge1 : q11EdgeS000G039082P05LogP2 = N3.frac (78848489007355513972650207221262337494450625) (2030692873899055775335032000207825007448263197121) := rfl
  have hBridge2 : q11EdgeS000G039082P05LogP1 = N3.frac (8879667167600118669025) (1425023815204172570369761) := rfl
  have hBridge3 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt4 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge8 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge10 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge9.trans hBridge8
  have hInt11 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2030692873899055775335032000207825007448263197121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8879667167600118669025 : Int) * (8879667167600118669025 : Int) * (2030692873899055775335032000207825007448263197121 : Int) = (78848489007355513972650207221262337494450625 : Int) * 1425023815204172570369761 * 1425023815204172570369761 := rfl
  have hBridge15 : (q11EdgeS000G039082P05LogP1 * (q11EdgeS000G039082P05LogY ^ 2)) = N3.frac (78848489007355513972650207221262337494450625) (2030692873899055775335032000207825007448263197121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2030692873899055775335032000207825007448263197121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2030692873899055775335032000207825007448263197121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78848489007355513972650207221262337494450625 : Int) * 2030692873899055775335032000207825007448263197121 = (78848489007355513972650207221262337494450625 : Int) * 2030692873899055775335032000207825007448263197121 := rfl
  have hBridge19 : (q11EdgeS000G039082P05LogP1 * (q11EdgeS000G039082P05LogY ^ 2)) = q11EdgeS000G039082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 1 q11EdgeS000G039082P05LogP1 q11EdgeS000G039082P05LogP2 q11EdgeS000G039082P05LogP1_exact hBridge19
theorem q11EdgeS000G039082P05LogP3_exact : (q11EdgeS000G039082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P05LogP3 := by
  have hBridge1 : q11EdgeS000G039082P05LogP3 = N3.frac (700148339053493629197078315518651115152660657172659437398579390625) (2893785706671558169561237370052520442024656369595291058186688419000658081) := rfl
  have hBridge2 : q11EdgeS000G039082P05LogP2 = N3.frac (78848489007355513972650207221262337494450625) (2030692873899055775335032000207825007448263197121) := rfl
  have hBridge3 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt4 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge8 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge10 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge9.trans hBridge8
  have hInt11 : (2030692873899055775335032000207825007448263197121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2893785706671558169561237370052520442024656369595291058186688419000658081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78848489007355513972650207221262337494450625 : Int) * (8879667167600118669025 : Int) * (2893785706671558169561237370052520442024656369595291058186688419000658081 : Int) = (700148339053493629197078315518651115152660657172659437398579390625 : Int) * 2030692873899055775335032000207825007448263197121 * 1425023815204172570369761 := rfl
  have hBridge15 : (q11EdgeS000G039082P05LogP2 * (q11EdgeS000G039082P05LogY ^ 2)) = N3.frac (700148339053493629197078315518651115152660657172659437398579390625) (2893785706671558169561237370052520442024656369595291058186688419000658081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2893785706671558169561237370052520442024656369595291058186688419000658081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2893785706671558169561237370052520442024656369595291058186688419000658081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (700148339053493629197078315518651115152660657172659437398579390625 : Int) * 2893785706671558169561237370052520442024656369595291058186688419000658081 = (700148339053493629197078315518651115152660657172659437398579390625 : Int) * 2893785706671558169561237370052520442024656369595291058186688419000658081 := rfl
  have hBridge19 : (q11EdgeS000G039082P05LogP2 * (q11EdgeS000G039082P05LogY ^ 2)) = q11EdgeS000G039082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 2 q11EdgeS000G039082P05LogP2 q11EdgeS000G039082P05LogP3 q11EdgeS000G039082P05LogP2_exact hBridge19
theorem q11EdgeS000G039082P05LogP4_exact : (q11EdgeS000G039082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P05LogP4 := by
  have hBridge1 : q11EdgeS000G039082P05LogP4 = N3.frac (6217084218743063325177815915668700401476758939977453779610795508566920881702670562890625) (4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641) := rfl
  have hBridge2 : q11EdgeS000G039082P05LogP3 = N3.frac (700148339053493629197078315518651115152660657172659437398579390625) (2893785706671558169561237370052520442024656369595291058186688419000658081) := rfl
  have hBridge3 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt4 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge8 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge10 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge9.trans hBridge8
  have hInt11 : (2893785706671558169561237370052520442024656369595291058186688419000658081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (700148339053493629197078315518651115152660657172659437398579390625 : Int) * (8879667167600118669025 : Int) * (4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641 : Int) = (6217084218743063325177815915668700401476758939977453779610795508566920881702670562890625 : Int) * 2893785706671558169561237370052520442024656369595291058186688419000658081 * 1425023815204172570369761 := rfl
  have hBridge15 : (q11EdgeS000G039082P05LogP3 * (q11EdgeS000G039082P05LogY ^ 2)) = N3.frac (6217084218743063325177815915668700401476758939977453779610795508566920881702670562890625) (4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6217084218743063325177815915668700401476758939977453779610795508566920881702670562890625 : Int) * 4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641 = (6217084218743063325177815915668700401476758939977453779610795508566920881702670562890625 : Int) * 4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641 := rfl
  have hBridge19 : (q11EdgeS000G039082P05LogP3 * (q11EdgeS000G039082P05LogY ^ 2)) = q11EdgeS000G039082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 3 q11EdgeS000G039082P05LogP3 q11EdgeS000G039082P05LogP4 q11EdgeS000G039082P05LogP3_exact hBridge19
theorem q11EdgeS000G039082P05LogP5_exact : (q11EdgeS000G039082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P05LogP5 := by
  have hBridge1 : q11EdgeS000G039082P05LogP5 = N3.frac (55205638615377613724151715544290401463320456800677235766600074341901240858664523398187177558599344431650390625) (5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801) := rfl
  have hBridge2 : q11EdgeS000G039082P05LogP4 = N3.frac (6217084218743063325177815915668700401476758939977453779610795508566920881702670562890625) (4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641) := rfl
  have hBridge3 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt4 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge8 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge10 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge9.trans hBridge8
  have hInt11 : (4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6217084218743063325177815915668700401476758939977453779610795508566920881702670562890625 : Int) * (8879667167600118669025 : Int) * (5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801 : Int) = (55205638615377613724151715544290401463320456800677235766600074341901240858664523398187177558599344431650390625 : Int) * 4123713548104406440612978627261205057218258968678431775283201112186556397359968303587140502688641 * 1425023815204172570369761 := rfl
  have hBridge15 : (q11EdgeS000G039082P05LogP4 * (q11EdgeS000G039082P05LogY ^ 2)) = N3.frac (55205638615377613724151715544290401463320456800677235766600074341901240858664523398187177558599344431650390625) (5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55205638615377613724151715544290401463320456800677235766600074341901240858664523398187177558599344431650390625 : Int) * 5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801 = (55205638615377613724151715544290401463320456800677235766600074341901240858664523398187177558599344431650390625 : Int) * 5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801 := rfl
  have hBridge19 : (q11EdgeS000G039082P05LogP4 * (q11EdgeS000G039082P05LogY ^ 2)) = q11EdgeS000G039082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 4 q11EdgeS000G039082P05LogP4 q11EdgeS000G039082P05LogP5 q11EdgeS000G039082P05LogP4_exact hBridge19
theorem q11EdgeS000G039082P05LogP6_exact : (q11EdgeS000G039082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P05LogP6 := by
  have hBridge1 : q11EdgeS000G039082P05LogP6 = N3.frac (490207696679365872261694140891277513216705374216666298693274187800407742972770081338683649808199876351738236779096686880996337890625) (8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561) := rfl
  have hBridge2 : q11EdgeS000G039082P05LogP5 = N3.frac (55205638615377613724151715544290401463320456800677235766600074341901240858664523398187177558599344431650390625) (5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801) := rfl
  have hBridge3 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hInt4 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge8 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge10 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge9.trans hBridge8
  have hInt11 : (5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55205638615377613724151715544290401463320456800677235766600074341901240858664523398187177558599344431650390625 : Int) * (8879667167600118669025 : Int) * (8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561 : Int) = (490207696679365872261694140891277513216705374216666298693274187800407742972770081338683649808199876351738236779096686880996337890625 : Int) * 5876390013128876478897961478498363083704944571228083784353995527947068849641037225798964367788530890273131402192024584801 * 1425023815204172570369761 := rfl
  have hBridge15 : (q11EdgeS000G039082P05LogP5 * (q11EdgeS000G039082P05LogY ^ 2)) = N3.frac (490207696679365872261694140891277513216705374216666298693274187800407742972770081338683649808199876351738236779096686880996337890625) (8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490207696679365872261694140891277513216705374216666298693274187800407742972770081338683649808199876351738236779096686880996337890625 : Int) * 8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561 = (490207696679365872261694140891277513216705374216666298693274187800407742972770081338683649808199876351738236779096686880996337890625 : Int) * 8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561 := rfl
  have hBridge19 : (q11EdgeS000G039082P05LogP5 * (q11EdgeS000G039082P05LogY ^ 2)) = q11EdgeS000G039082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05LogY ^ 2) 5 q11EdgeS000G039082P05LogP5 q11EdgeS000G039082P05LogP6 q11EdgeS000G039082P05LogP5_exact hBridge19
def q11EdgeS000G039082P05LogPositive : QI := ⟨((468036127925 : Rat) / 549755813888), ((234018063963 : Rat) / 274877906944)⟩
theorem q11EdgeS000G039082P05LogPositive_exact : logPos q11EdgeS000G039082P05LogArgument q11EdgeS000G039082P05LogK = q11EdgeS000G039082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082P05LogArgument q11EdgeS000G039082P05LogK q11EdgeS000G039082P05LogDown q11EdgeS000G039082P05LogUp q11EdgeS000G039082P05LogY q11EdgeS000G039082P05LogH0 q11EdgeS000G039082P05LogP6 q11EdgeS000G039082P05LogPositive
    q11EdgeS000G039082P05LogDown_exact q11EdgeS000G039082P05LogUp_exact q11EdgeS000G039082P05LogY_exact q11EdgeS000G039082P05LogH0_exact q11EdgeS000G039082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P05LogDown = N3.frac (643987799793) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082P05LogUp = N3.frac (1287975599587) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P05LogY = N3.frac (94231985905) (1193743613681) := rfl
  have hBridge7 : q11EdgeS000G039082P05LogH0 = N3.frac (4080828619068383684933020443057934853481038885408136130244613374417433797352708883118804620860882096456682755566697451663868) (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093) := rfl
  have hBridge8 : q11EdgeS000G039082P05LogP6 = N3.frac (490207696679365872261694140891277513216705374216666298693274187800407742972770081338683649808199876351738236779096686880996337890625) (8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (643987799793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643987799792 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1193743613681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193743613680 rfl
  have hInt15 : (0 : Int) * 1193743613681 ≤ (94231985905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94231985905 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G039082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94231985905 : Int) * (4080828619068383684933020443057934853481038885408136130244613374417433797352708883118804620860882096456682755566697451663868 : Int) * (4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 : Int) = (384544584912772545629740343259312172211633496434536393997531651700278109178411089787619489473411510679172979865617594552589028173780540 : Int) * 1193743613681 * 4072338279098311399876287304599365617007526587861062062557318900867318712801238797478682306877451906959280061719073037267093 := rfl
  have hBridge21 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0) = N3.frac (384544584912772545629740343259312172211633496434536393997531651700278109178411089787619489473411510679172979865617594552589028173780540) (4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (384544584912772545629740343259312172211633496434536393997531651700278109178411089787619489473411510679172979865617594552589028173780540 : Int) * (4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 : Int) = (769089169825545091259480686518624344423266992869072787995063303400556218356822179575238978946823021358345959731235189105178056347561080 : Int) * 1 * 4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) = N3.frac (769089169825545091259480686518624344423266992869072787995063303400556218356822179575238978946823021358345959731235189105178056347561080) (4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9996403907130129470158202234630230754717167178804157232913621520333536221852561410439434849707452413715925004876153837522321754757894291964603179094273237041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94231985905 : Int) * (490207696679365872261694140891277513216705374216666298693274187800407742972770081338683649808199876351738236779096686880996337890625 : Int) * (9996403907130129470158202234630230754717167178804157232913621520333536221852561410439434849707452413715925004876153837522321754757894291964603179094273237041 : Int) = (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625 : Int) * 1193743613681 * 8373995716136609300098656361366471891336184113099180076528777949756819715079109859472446899204239826460824534737286447258444669202928311070602561 := rfl
  have hBridge31 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) = N3.frac (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625) (9996403907130129470158202234630230754717167178804157232913621520333536221852561410439434849707452413715925004876153837522321754757894291964603179094273237041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1193743613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94231985905 : Int) * (94231985905 : Int) * (1425023815204172570369761 : Int) = (8879667167600118669025 : Int) * 1193743613681 * 1193743613681 := rfl
  have hBridge36 : (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) = N3.frac (8879667167600118669025) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G039082P05LogY ^ 2) = (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogY) := pow_two q11EdgeS000G039082P05LogY
  have hBridge38 : (q11EdgeS000G039082P05LogY ^ 2) = N3.frac (8879667167600118669025) (1425023815204172570369761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1425023815204172570369761 - (8879667167600118669025 : Int) * 1) * (1425023815204172570369761 : Int) = (1416144148036572451700736 : Int) * 1 * 1425023815204172570369761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2)) = N3.frac (1416144148036572451700736) (1425023815204172570369761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9996403907130129470158202234630230754717167178804157232913621520333536221852561410439434849707452413715925004876153837522321754757894291964603179094273237041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1425023815204172570369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9934113902836064359270674074991242584942767339771488616828049015283274998310906151870351812680206213722665869445924876620229312618854027074444022669708886016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1416144148036572451700736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625 : Int) * 1425023815204172570369761 * (9934113902836064359270674074991242584942767339771488616828049015283274998310906151870351812680206213722665869445924876620229312618854027074444022669708886016 : Int) = (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625 : Int) * 9996403907130129470158202234630230754717167178804157232913621520333536221852561410439434849707452413715925004876153837522321754757894291964603179094273237041 * (1416144148036572451700736 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))) = N3.frac (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625) (9934113902836064359270674074991242584942767339771488616828049015283274998310906151870351812680206213722665869445924876620229312618854027074444022669708886016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9934113902836064359270674074991242584942767339771488616828049015283274998310906151870351812680206213722665869445924876620229312618854027074444022669708886016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4967056951418032179635337037495621292471383669885744308414024507641637499155453075935175906340103106861332934722962438310114656309427013537222011334854443008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625 : Int) * (4967056951418032179635337037495621292471383669885744308414024507641637499155453075935175906340103106861332934722962438310114656309427013537222011334854443008 : Int) = (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625 : Int) * 1 * 9934113902836064359270674074991242584942767339771488616828049015283274998310906151870351812680206213722665869445924876620229312618854027074444022669708886016 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2)))) = N3.frac (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625) (4967056951418032179635337037495621292471383669885744308414024507641637499155453075935175906340103106861332934722962438310114656309427013537222011334854443008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G039082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G039082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G039082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G039082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1287975599587 : Int) * 549755813888 - (643987799793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G039082P05LogUp - q11EdgeS000G039082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287975599586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (643987799793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1287975599586 : Int) = (1 : Int) * 1099511627776 * (643987799793 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G039082P05LogUp - q11EdgeS000G039082P05LogDown) / q11EdgeS000G039082P05LogDown) = N3.frac (1) (1287975599586) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4967056951418032179635337037495621292471383669885744308414024507641637499155453075935175906340103106861332934722962438310114656309427013537222011334854443008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((769089169825545091259480686518624344423266992869072787995063303400556218356822179575238978946823021358345959731235189105178056347561080 : Int) * 4967056951418032179635337037495621292471383669885744308414024507641637499155453075935175906340103106861332934722962438310114656309427013537222011334854443008 - (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625 : Int) * 4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333) * (382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616 : Int) = (60507840398149295254277805404703049809185474115056867286181041326561904889025320664203494800915107316879284828693594953929226058395077188188477621947854836035 : Int) * 4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 * 4967056951418032179635337037495621292471383669885744308414024507641637499155453075935175906340103106861332934722962438310114656309427013537222011334854443008 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))))) = N3.frac (60507840398149295254277805404703049809185474115056867286181041326561904889025320664203494800915107316879284828693594953929226058395077188188477621947854836035) (382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G039082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((60507840398149295254277805404703049809185474115056867286181041326561904889025320664203494800915107316879284828693594953929226058395077188188477621947854836035 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616) * (182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 : Int) = (155263546732887237716482112956105171655375548178874938044992208643031736640394545068381847483337856700547835560779051164090406922424846267377533092779830527419459042053902111 : Int) * 382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))))) + ((q11EdgeS000G039082P05LogK : Rat) * L2.lo)) = N3.frac (155263546732887237716482112956105171655375548178874938044992208643031736640394545068381847483337856700547835560779051164090406922424846267377533092779830527419459042053902111) (182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4967056951418032179635337037495621292471383669885744308414024507641637499155453075935175906340103106861332934722962438310114656309427013537222011334854443008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (127487795086396159277306983962387613173432180860400770582626629029468695811656628949002848262729313076107545324556035916626276178608626680788698290927930703872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((769089169825545091259480686518624344423266992869072787995063303400556218356822179575238978946823021358345959731235189105178056347561080 : Int) * 4967056951418032179635337037495621292471383669885744308414024507641637499155453075935175906340103106861332934722962438310114656309427013537222011334854443008 + (46193244764012520179301992755887946762880032033722649074553133183108345389062933103512541219980246701799740350417391596802245324465992431640625 : Int) * 4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333) * (127487795086396159277306983962387613173432180860400770582626629029468695811656628949002848262729313076107545324556035916626276178608626680788698290927930703872 : Int) = (20169280132718803004657154444270220772023293619619450270371411538173128690511839783131136830871016082742387262228557371314396778900328244656148461594109164095 : Int) * 4861327813422283000753357023334229883586707022368951774907789148916076045332504196395621128574046838630855573394658960548791982205899333 * 4967056951418032179635337037495621292471383669885744308414024507641637499155453075935175906340103106861332934722962438310114656309427013537222011334854443008 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))))) = N3.frac (20169280132718803004657154444270220772023293619619450270371411538173128690511839783131136830871016082742387262228557371314396778900328244656148461594109164095) (127487795086396159277306983962387613173432180860400770582626629029468695811656628949002848262729313076107545324556035916626276178608626680788698290927930703872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (127487795086396159277306983962387613173432180860400770582626629029468695811656628949002848262729313076107545324556035916626276178608626680788698290927930703872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287975599586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((20169280132718803004657154444270220772023293619619450270371411538173128690511839783131136830871016082742387262228557371314396778900328244656148461594109164095 : Int) * 1287975599586 + (1 : Int) * 127487795086396159277306983962387613173432180860400770582626629029468695811656628949002848262729313076107545324556035916626276178608626680788698290927930703872) * (382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616 : Int) = (60507840398453358261598612066334465505793364254091784323525373292834480938170302929316640629065342702624774476979598714536674965133061758336535718272150974141 : Int) * 127487795086396159277306983962387613173432180860400770582626629029468695811656628949002848262729313076107545324556035916626276178608626680788698290927930703872 * 1287975599586 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))))) + ((q11EdgeS000G039082P05LogUp - q11EdgeS000G039082P05LogDown) / q11EdgeS000G039082P05LogDown)) = N3.frac (60507840398453358261598612066334465505793364254091784323525373292834480938170302929316640629065342702624774476979598714536674965133061758336535718272150974141) (382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G039082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((60507840398453358261598612066334465505793364254091784323525373292834480938170302929316640629065342702624774476979598714536674965133061758336535718272150974141 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616) * (182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 : Int) = (155263546733032226256990035151010740815093017914460188840768875526907477817425519529079761566620902122430702512280035212855480480617887438402779200291409095948762638012985569 : Int) * 382463385259188477831920951887162839520296542581202311747879887088406087434969886847008544788187939228322635973668107749878828535825880042366094872783792111616 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))))) + ((q11EdgeS000G039082P05LogUp - q11EdgeS000G039082P05LogDown) / q11EdgeS000G039082P05LogDown)) + ((q11EdgeS000G039082P05LogK : Rat) * L2.hi)) = N3.frac (155263546733032226256990035151010740815093017914460188840768875526907477817425519529079761566620902122430702512280035212855480480617887438402779200291409095948762638012985569) (182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936072255850 : Int) * 182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 ≤ (155263546732887237716482112956105171655375548178874938044992208643031736640394545068381847483337856700547835560779051164090406922424846267377533092779830527419459042053902111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74154373314287118666705293244202242629723810096129332497630465219648196255822559718429271964586153013158057103274200638452796938051351737514147388469212066047548398172635136 rfl
  have hInt114 : (155263546732887237716482112956105171655375548178874938044992208643031736640394545068381847483337856700547835560779051164090406922424846267377533092779830527419459042053902111 : Int) * 1099511627776 < ((936072255850 : Int)+1) * 182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108218380429451283619786554693936165802424428363077397271065312238736359291400477451508121599727706558452696897231298128388532892035299131076252769832995933952451601827364863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))))) + ((q11EdgeS000G039082P05LogK : Rat) * L2.lo))) = N3.frac (936072255850) 1099511627776 := root129_rdn_cert (936072255850 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936072255852 : Int)-1) * 182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 < (155263546733032226256990035151010740815093017914460188840768875526907477817425519529079761566620902122430702512280035212855480480617887438402779200291409095948762638012985569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51198205753280762724394526714763511434930986118524954378864437037060552762046773266827980357247986092029121026265692456818426297718255329987399881137567214709617196787564543 rfl
  have hInt118 : (155263546733032226256990035151010740815093017914460188840768875526907477817425519529079761566620902122430702512280035212855480480617887438402779200291409095948762638012985569 : Int) * 1099511627776 ≤ (936072255852 : Int) * 182372753743738402286491847938138408432148238459206729768695777458384555547223037169937393564313859571610754000505498766841329830086650868590400158302208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131174547990457639562097321223374896997217252340681775389831340421324002785176263903109413207065873479581632974239806310022903532368395538603000277164640785290382803212435456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))))) + ((q11EdgeS000G039082P05LogUp - q11EdgeS000G039082P05LogDown) / q11EdgeS000G039082P05LogDown)) + ((q11EdgeS000G039082P05LogK : Rat) * L2.hi))) = N3.frac (936072255852) 1099511627776 := root129_rup_cert (936072255852 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G039082P05LogPositive.lo = N3.frac (468036127925) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G039082P05LogPositive.hi = N3.frac (234018063963) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936072255850 : Int) * 549755813888 = (468036127925 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))))) + ((q11EdgeS000G039082P05LogK : Rat) * L2.lo))) = q11EdgeS000G039082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936072255852 : Int) * 274877906944 = (234018063963 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P05LogY * q11EdgeS000G039082P05LogP6) / ((1 : Rat) - (q11EdgeS000G039082P05LogY ^ 2))))) + ((q11EdgeS000G039082P05LogUp - q11EdgeS000G039082P05LogDown) / q11EdgeS000G039082P05LogDown)) + ((q11EdgeS000G039082P05LogK : Rat) * L2.hi))) = q11EdgeS000G039082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G039082P05LogValue : QI := ⟨((468036127925 : Rat) / 549755813888), ((234018063963 : Rat) / 274877906944)⟩
theorem q11EdgeS000G039082P05LogValue_exact : logI q11EdgeS000G039082P05LogArgument = q11EdgeS000G039082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082P05LogArgument q11EdgeS000G039082P05LogK q11EdgeS000G039082P05LogPositive q11EdgeS000G039082P05LogValue q11EdgeS000G039082P05LogK_exact q11EdgeS000G039082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P05LogArgument = N3.frac (14669495646484578330552850579050093701927369) (6261485482370436659412845626012710006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6261485482370436659412845626012710006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6261485482370436659412845626012710006249999 rfl
  have hInt7 : (0 : Int) * 6261485482370436659412845626012710006250000 < (14669495646484578330552850579050093701927369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14669495646484578330552850579050093701927368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P05LogPositive.lo = N3.frac (468036127925) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G039082P05LogPositive.hi = N3.frac (234018063963) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G039082P05LogValue.lo = N3.frac (468036127925) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G039082P05LogValue.hi = N3.frac (234018063963) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468036127925 : Int) * 549755813888 = (468036127925 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G039082P05LogPositive.lo = q11EdgeS000G039082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (234018063963 : Int) * 274877906944 = (234018063963 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G039082P05LogPositive.hi = q11EdgeS000G039082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082P05AtanMagnitude : Rat := ((3826146097626561157213 : Rat) / 173498374925000000000)
def q11EdgeS000G039082P05AtanReduced : Rat := ((173498374925000000000 : Rat) / 3826146097626561157213)
def q11EdgeS000G039082P05AtanRatio : Rat := ((173498374925000000000 : Rat) / 3826146097626561157213)
def q11EdgeS000G039082P05AtanDown : Rat := ((49857866313 : Rat) / 1099511627776)
def q11EdgeS000G039082P05AtanUp : Rat := ((24928933157 : Rat) / 549755813888)
def q11EdgeS000G039082P05AtanIndex : Nat := 0
theorem q11EdgeS000G039082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082P05AtanArgument = q11EdgeS000G039082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082P05AtanArgument = N3.frac (3826146097626561157213) (173498374925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (173498374925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173498374924999999999 rfl
  have hInt5 : (0 : Int) * 173498374925000000000 ≤ (3826146097626561157213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3826146097626561157213 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082P05AtanMagnitude = N3.frac (3826146097626561157213) (173498374925000000000) := rfl
  have hInt8 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3826146097626561157213 : Int) * 173498374925000000000 = (3826146097626561157213 : Int) * 173498374925000000000 := rfl
  have hBridge11 : q11EdgeS000G039082P05AtanArgument = q11EdgeS000G039082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082P05AtanMagnitude = q11EdgeS000G039082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G039082P05AtanMagnitude = N3.frac (3826146097626561157213) (173498374925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (173498374925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173498374924999999999 rfl
  have hInt5 : (1 : Int) * 173498374925000000000 < (3826146097626561157213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3652647722701561157212 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 173498374925000000000 * (3826146097626561157213 : Int) = (173498374925000000000 : Int) * 1 * (3826146097626561157213 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082P05AtanMagnitude) = N3.frac (173498374925000000000) (3826146097626561157213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082P05AtanReduced = N3.frac (173498374925000000000) (3826146097626561157213) := rfl
  have hInt14 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (173498374925000000000 : Int) * 3826146097626561157213 = (173498374925000000000 : Int) * 3826146097626561157213 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082P05AtanMagnitude) = q11EdgeS000G039082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082P05AtanIndex_exact : atIdx q11EdgeS000G039082P05AtanReduced = q11EdgeS000G039082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G039082P05AtanReduced = N3.frac (173498374925000000000) (3826146097626561157213) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3826146097626561157213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3826146097626561157212 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (173498374925000000000 : Int) * 8 < (1 : Int) * 3826146097626561157213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2438159098226561157212 rfl
  have hBridge13 : q11EdgeS000G039082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082P05AtanIndex]
theorem q11EdgeS000G039082P05AtanRatio_exact : (q11EdgeS000G039082P05AtanReduced - (q11EdgeS000G039082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082P05AtanReduced * ((q11EdgeS000G039082P05AtanIndex : Rat) / 4)) = q11EdgeS000G039082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G039082P05AtanReduced = N3.frac (173498374925000000000) (3826146097626561157213) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((173498374925000000000 : Int) * 1 - (0 : Int) * 3826146097626561157213) * (3826146097626561157213 : Int) = (173498374925000000000 : Int) * 3826146097626561157213 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082P05AtanReduced - ((q11EdgeS000G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (173498374925000000000) (3826146097626561157213) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173498374925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3826146097626561157213 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082P05AtanReduced * ((q11EdgeS000G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082P05AtanReduced * ((q11EdgeS000G039082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (173498374925000000000 : Int) * 1 * (3826146097626561157213 : Int) = (173498374925000000000 : Int) * 3826146097626561157213 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P05AtanReduced - ((q11EdgeS000G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P05AtanReduced * ((q11EdgeS000G039082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (173498374925000000000) (3826146097626561157213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082P05AtanRatio = N3.frac (173498374925000000000) (3826146097626561157213) := rfl
  have hInt35 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3826146097626561157213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (173498374925000000000 : Int) * 3826146097626561157213 = (173498374925000000000 : Int) * 3826146097626561157213 := rfl
  have hBridge38 : ((q11EdgeS000G039082P05AtanReduced - ((q11EdgeS000G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P05AtanReduced * ((q11EdgeS000G039082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082P05AtanDown_exact : rdn q11EdgeS000G039082P05AtanRatio = q11EdgeS000G039082P05AtanDown := by
  have hBridge1 : q11EdgeS000G039082P05AtanRatio = N3.frac (173498374925000000000) (3826146097626561157213) := rfl
  have hInt2 : 0 < (3826146097626561157213 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49857866313 : Int) * 3826146097626561157213 ≤ (173498374925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805759142555670334331 rfl
  have hInt4 : (173498374925000000000 : Int) * 1099511627776 < ((49857866313 : Int)+1) * 3826146097626561157213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3020386955070890822881 rfl
  have hBridge5 : (rdn q11EdgeS000G039082P05AtanRatio) = N3.frac (49857866313) 1099511627776 := root129_rdn_cert (49857866313 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49857866313 : Int) * 1099511627776 = (49857866313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082P05AtanRatio) = q11EdgeS000G039082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082P05AtanUp_exact : rup q11EdgeS000G039082P05AtanRatio = q11EdgeS000G039082P05AtanUp := by
  have hBridge1 : q11EdgeS000G039082P05AtanRatio = N3.frac (173498374925000000000) (3826146097626561157213) := rfl
  have hInt2 : 0 < (3826146097626561157213 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49857866314 : Int)-1) * 3826146097626561157213 < (173498374925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805759142555670334330 rfl
  have hInt4 : (173498374925000000000 : Int) * 1099511627776 ≤ (49857866314 : Int) * 3826146097626561157213 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3020386955070890822882 rfl
  have hBridge5 : (rup q11EdgeS000G039082P05AtanRatio) = N3.frac (49857866314) 1099511627776 := root129_rup_cert (49857866314 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P05AtanUp = N3.frac (24928933157) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49857866314 : Int) * 549755813888 = (24928933157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082P05AtanRatio) = q11EdgeS000G039082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082P05AtanH0 : Rat := ((993485637265130062510109313447811498219995392041823496392759093258037723523653626587111323117315971891363185921297329392557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G039082P05AtanH1 : Rat := ((821341935202238347786799611876439395014624911485042740638001884744479222293453672490468427365915561 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G039082P05AtanH2 : Rat := ((135847727418849442568179725781283236988663751968924449115825426841322332557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G039082P05AtanH3 : Rat := ((16050850485636261480602063268385318368514716605031 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G039082P05AtanH4 : Rat := ((13275811754261356099842215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G039082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P05AtanP1 : Rat := ((2485806833284980213969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G039082P05AtanP2 : Rat := ((6179235612406301415389098222707817022732961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G039082P05AtanP3 : Rat := ((15360386109797483517620204244036740078520542097829852762928932209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G039082P05AtanP4 : Rat := ((38182952753630278894521721988791284577374392157523624417474092349461237029061515827521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G039082P05AtanP5 : Rat := ((94915444869971698877395557407541669727568853722936361949155141402427926695737264871802727902783414678840849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G039082P05AtanP6 : Rat := ((235941461442059469374055663976565471388471153035698799229513515746477205065927166276910342952151940680228187109561737564917619681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G039082P05AtanH6_exact : hsum (-q11EdgeS000G039082P05AtanDown ^ 2) 6 0 = q11EdgeS000G039082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge8 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (-2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082P05AtanH5_exact : hsum (-q11EdgeS000G039082P05AtanDown ^ 2) 5 1 = q11EdgeS000G039082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge8 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (-2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2485806833284980213969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH6)) = q11EdgeS000G039082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P05AtanDown ^ 2) 5 0 q11EdgeS000G039082P05AtanH6 q11EdgeS000G039082P05AtanH5 q11EdgeS000G039082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1947d82f6661da98 : q11EdgeS000G039082P05AtanH4 = N3.frac (13275811754261356099842215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanH4_exact : hsum (-q11EdgeS000G039082P05AtanDown ^ 2) 4 2 = q11EdgeS000G039082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge8 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (-2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P05AtanH4 = N3.frac (13275811754261356099842215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1947d82f6661da98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2485806833284980213969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2485806833284980213969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH5) = N3.frac (-2485806833284980213969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2485806833284980213969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275811754261356099842215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH5)) = N3.frac (13275811754261356099842215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275811754261356099842215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275811754261356099842215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH5)) = q11EdgeS000G039082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P05AtanDown ^ 2) 4 1 q11EdgeS000G039082P05AtanH5 q11EdgeS000G039082P05AtanH4 q11EdgeS000G039082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_edc1d6b734e937f3 : q11EdgeS000G039082P05AtanH3 = N3.frac (16050850485636261480602063268385318368514716605031) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanH3_exact : hsum (-q11EdgeS000G039082P05AtanDown ^ 2) 3 3 = q11EdgeS000G039082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge8 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (-2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P05AtanH3 = N3.frac (16050850485636261480602063268385318368514716605031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edc1d6b734e937f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P05AtanH4 = N3.frac (13275811754261356099842215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1947d82f6661da98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2485806833284980213969 : Int) * (13275811754261356099842215 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3666789286238659948352841641970692528648766815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH4) = N3.frac (-3666789286238659948352841641970692528648766815) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3666789286238659948352841641970692528648766815 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16050850485636261480602063268385318368514716605031 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH4)) = N3.frac (16050850485636261480602063268385318368514716605031) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16050850485636261480602063268385318368514716605031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16050850485636261480602063268385318368514716605031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH4)) = q11EdgeS000G039082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P05AtanDown ^ 2) 3 2 q11EdgeS000G039082P05AtanH4 q11EdgeS000G039082P05AtanH3 q11EdgeS000G039082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a76c463d4d5ea56a : q11EdgeS000G039082P05AtanH2 = N3.frac (135847727418849442568179725781283236988663751968924449115825426841322332557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanH2_exact : hsum (-q11EdgeS000G039082P05AtanDown ^ 2) 2 4 = q11EdgeS000G039082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge8 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (-2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P05AtanH2 = N3.frac (135847727418849442568179725781283236988663751968924449115825426841322332557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a76c463d4d5ea56a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P05AtanH3 = N3.frac (16050850485636261480602063268385318368514716605031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edc1d6b734e937f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2485806833284980213969 : Int) * (16050850485636261480602063268385318368514716605031 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-39899313817230161946836355184297746010501618099642131907650131641878039 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH3) = N3.frac (-39899313817230161946836355184297746010501618099642131907650131641878039) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-39899313817230161946836355184297746010501618099642131907650131641878039 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135847727418849442568179725781283236988663751968924449115825426841322332557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH3)) = N3.frac (135847727418849442568179725781283236988663751968924449115825426841322332557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135847727418849442568179725781283236988663751968924449115825426841322332557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135847727418849442568179725781283236988663751968924449115825426841322332557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH3)) = q11EdgeS000G039082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P05AtanDown ^ 2) 2 3 q11EdgeS000G039082P05AtanH3 q11EdgeS000G039082P05AtanH2 q11EdgeS000G039082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_192d075a3b3d88ff : q11EdgeS000G039082P05AtanH1 = N3.frac (821341935202238347786799611876439395014624911485042740638001884744479222293453672490468427365915561) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanH1_exact : hsum (-q11EdgeS000G039082P05AtanDown ^ 2) 1 5 = q11EdgeS000G039082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge8 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (-2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P05AtanH1 = N3.frac (821341935202238347786799611876439395014624911485042740638001884744479222293453672490468427365915561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_192d075a3b3d88ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P05AtanH2 = N3.frac (135847727418849442568179725781283236988663751968924449115825426841322332557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a76c463d4d5ea56a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2485806833284980213969 : Int) * (135847727418849442568179725781283236988663751968924449115825426841322332557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-337691209104011311761248332946056369138776540756191930536378089025124044030979756123992034888733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH2) = N3.frac (-337691209104011311761248332946056369138776540756191930536378089025124044030979756123992034888733) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-337691209104011311761248332946056369138776540756191930536378089025124044030979756123992034888733 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821341935202238347786799611876439395014624911485042740638001884744479222293453672490468427365915561 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH2)) = N3.frac (821341935202238347786799611876439395014624911485042740638001884744479222293453672490468427365915561) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821341935202238347786799611876439395014624911485042740638001884744479222293453672490468427365915561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821341935202238347786799611876439395014624911485042740638001884744479222293453672490468427365915561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH2)) = q11EdgeS000G039082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P05AtanDown ^ 2) 1 4 q11EdgeS000G039082P05AtanH2 q11EdgeS000G039082P05AtanH1 q11EdgeS000G039082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a2237d76d04847ce : q11EdgeS000G039082P05AtanH0 = N3.frac (993485637265130062510109313447811498219995392041823496392759093258037723523653626587111323117315971891363185921297329392557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanH0_exact : hsum (-q11EdgeS000G039082P05AtanDown ^ 2) 0 6 = q11EdgeS000G039082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge8 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (-2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P05AtanH0 = N3.frac (993485637265130062510109313447811498219995392041823496392759093258037723523653626587111323117315971891363185921297329392557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2237d76d04847ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P05AtanH1 = N3.frac (821341935202238347786799611876439395014624911485042740638001884744479222293453672490468427365915561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_192d075a3b3d88ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2485806833284980213969 : Int) * (821341935202238347786799611876439395014624911485042740638001884744479222293453672490468427365915561 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-680565798329744507419567773348073396941338197427556047044759010111610952830233345302137895537093211459535288210455557203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH1) = N3.frac (-680565798329744507419567773348073396941338197427556047044759010111610952830233345302137895537093211459535288210455557203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-680565798329744507419567773348073396941338197427556047044759010111610952830233345302137895537093211459535288210455557203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993485637265130062510109313447811498219995392041823496392759093258037723523653626587111323117315971891363185921297329392557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH1)) = N3.frac (993485637265130062510109313447811498219995392041823496392759093258037723523653626587111323117315971891363185921297329392557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993485637265130062510109313447811498219995392041823496392759093258037723523653626587111323117315971891363185921297329392557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993485637265130062510109313447811498219995392041823496392759093258037723523653626587111323117315971891363185921297329392557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P05AtanDown ^ 2)) * q11EdgeS000G039082P05AtanH1)) = q11EdgeS000G039082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P05AtanDown ^ 2) 0 5 q11EdgeS000G039082P05AtanH1 q11EdgeS000G039082P05AtanH0 q11EdgeS000G039082P05AtanH1_exact hBridge33
theorem q11EdgeS000G039082P05AtanP0_exact : (q11EdgeS000G039082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd47324644394cfd : q11EdgeS000G039082P05AtanP1 = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanP1_exact : (q11EdgeS000G039082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G039082P05AtanP1 = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd47324644394cfd
  have hBridge2 : q11EdgeS000G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge10 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2485806833284980213969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P05AtanP0 * (q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2485806833284980213969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2485806833284980213969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P05AtanP0 * (q11EdgeS000G039082P05AtanDown ^ 2)) = q11EdgeS000G039082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05AtanDown ^ 2) 0 q11EdgeS000G039082P05AtanP0 q11EdgeS000G039082P05AtanP1 q11EdgeS000G039082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7fd466f97837c9c3 : q11EdgeS000G039082P05AtanP2 = N3.frac (6179235612406301415389098222707817022732961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanP2_exact : (q11EdgeS000G039082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G039082P05AtanP2 = N3.frac (6179235612406301415389098222707817022732961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7fd466f97837c9c3
  have hBridge2 : q11EdgeS000G039082P05AtanP1 = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd47324644394cfd
  have hBridge3 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge10 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2485806833284980213969 : Int) * (2485806833284980213969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6179235612406301415389098222707817022732961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P05AtanP1 * (q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (6179235612406301415389098222707817022732961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6179235612406301415389098222707817022732961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6179235612406301415389098222707817022732961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P05AtanP1 * (q11EdgeS000G039082P05AtanDown ^ 2)) = q11EdgeS000G039082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05AtanDown ^ 2) 1 q11EdgeS000G039082P05AtanP1 q11EdgeS000G039082P05AtanP2 q11EdgeS000G039082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cbbe0d622e4c5f31 : q11EdgeS000G039082P05AtanP3 = N3.frac (15360386109797483517620204244036740078520542097829852762928932209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanP3_exact : (q11EdgeS000G039082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G039082P05AtanP3 = N3.frac (15360386109797483517620204244036740078520542097829852762928932209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbbe0d622e4c5f31
  have hBridge2 : q11EdgeS000G039082P05AtanP2 = N3.frac (6179235612406301415389098222707817022732961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7fd466f97837c9c3
  have hBridge3 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge10 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6179235612406301415389098222707817022732961 : Int) * (2485806833284980213969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15360386109797483517620204244036740078520542097829852762928932209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P05AtanP2 * (q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (15360386109797483517620204244036740078520542097829852762928932209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15360386109797483517620204244036740078520542097829852762928932209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15360386109797483517620204244036740078520542097829852762928932209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P05AtanP2 * (q11EdgeS000G039082P05AtanDown ^ 2)) = q11EdgeS000G039082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05AtanDown ^ 2) 2 q11EdgeS000G039082P05AtanP2 q11EdgeS000G039082P05AtanP3 q11EdgeS000G039082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_231e2f5a6f696d51 : q11EdgeS000G039082P05AtanP4 = N3.frac (38182952753630278894521721988791284577374392157523624417474092349461237029061515827521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanP4_exact : (q11EdgeS000G039082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G039082P05AtanP4 = N3.frac (38182952753630278894521721988791284577374392157523624417474092349461237029061515827521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_231e2f5a6f696d51
  have hBridge2 : q11EdgeS000G039082P05AtanP3 = N3.frac (15360386109797483517620204244036740078520542097829852762928932209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbbe0d622e4c5f31
  have hBridge3 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge10 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15360386109797483517620204244036740078520542097829852762928932209 : Int) * (2485806833284980213969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38182952753630278894521721988791284577374392157523624417474092349461237029061515827521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P05AtanP3 * (q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (38182952753630278894521721988791284577374392157523624417474092349461237029061515827521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38182952753630278894521721988791284577374392157523624417474092349461237029061515827521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38182952753630278894521721988791284577374392157523624417474092349461237029061515827521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P05AtanP3 * (q11EdgeS000G039082P05AtanDown ^ 2)) = q11EdgeS000G039082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05AtanDown ^ 2) 3 q11EdgeS000G039082P05AtanP3 q11EdgeS000G039082P05AtanP4 q11EdgeS000G039082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0606bb46fb841b7a : q11EdgeS000G039082P05AtanP5 = N3.frac (94915444869971698877395557407541669727568853722936361949155141402427926695737264871802727902783414678840849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanP5_exact : (q11EdgeS000G039082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G039082P05AtanP5 = N3.frac (94915444869971698877395557407541669727568853722936361949155141402427926695737264871802727902783414678840849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0606bb46fb841b7a
  have hBridge2 : q11EdgeS000G039082P05AtanP4 = N3.frac (38182952753630278894521721988791284577374392157523624417474092349461237029061515827521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_231e2f5a6f696d51
  have hBridge3 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge10 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38182952753630278894521721988791284577374392157523624417474092349461237029061515827521 : Int) * (2485806833284980213969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (94915444869971698877395557407541669727568853722936361949155141402427926695737264871802727902783414678840849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P05AtanP4 * (q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (94915444869971698877395557407541669727568853722936361949155141402427926695737264871802727902783414678840849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94915444869971698877395557407541669727568853722936361949155141402427926695737264871802727902783414678840849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (94915444869971698877395557407541669727568853722936361949155141402427926695737264871802727902783414678840849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P05AtanP4 * (q11EdgeS000G039082P05AtanDown ^ 2)) = q11EdgeS000G039082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05AtanDown ^ 2) 4 q11EdgeS000G039082P05AtanP4 q11EdgeS000G039082P05AtanP5 q11EdgeS000G039082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04c0d5c8b666a61f : q11EdgeS000G039082P05AtanP6 = N3.frac (235941461442059469374055663976565471388471153035698799229513515746477205065927166276910342952151940680228187109561737564917619681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanP6_exact : (q11EdgeS000G039082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G039082P05AtanP6 = N3.frac (235941461442059469374055663976565471388471153035698799229513515746477205065927166276910342952151940680228187109561737564917619681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04c0d5c8b666a61f
  have hBridge2 : q11EdgeS000G039082P05AtanP5 = N3.frac (94915444869971698877395557407541669727568853722936361949155141402427926695737264871802727902783414678840849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0606bb46fb841b7a
  have hBridge3 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49857866313 : Int) * (49857866313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2485806833284980213969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P05AtanDown ^ 2) = (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanDown) := pow_two q11EdgeS000G039082P05AtanDown
  have hBridge10 : (q11EdgeS000G039082P05AtanDown ^ 2) = N3.frac (2485806833284980213969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94915444869971698877395557407541669727568853722936361949155141402427926695737264871802727902783414678840849 : Int) * (2485806833284980213969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (235941461442059469374055663976565471388471153035698799229513515746477205065927166276910342952151940680228187109561737564917619681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P05AtanP5 * (q11EdgeS000G039082P05AtanDown ^ 2)) = N3.frac (235941461442059469374055663976565471388471153035698799229513515746477205065927166276910342952151940680228187109561737564917619681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235941461442059469374055663976565471388471153035698799229513515746477205065927166276910342952151940680228187109561737564917619681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (235941461442059469374055663976565471388471153035698799229513515746477205065927166276910342952151940680228187109561737564917619681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P05AtanP5 * (q11EdgeS000G039082P05AtanDown ^ 2)) = q11EdgeS000G039082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P05AtanDown ^ 2) 5 q11EdgeS000G039082P05AtanP5 q11EdgeS000G039082P05AtanP6 q11EdgeS000G039082P05AtanP5_exact hBridge19
def q11EdgeS000G039082P05AtanSeries : QI := ⟨((778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Rat) / (5005 * 2 ^ 520)), ((778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G039082P05AtanShifted : QI := ⟨((778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Rat) / (5005 * 2 ^ 520)), ((778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G039082P05AtanPositive : QI := ⟨((499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923 : Rat) / (95462799072265625 * 2 ^ 520)), ((499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G039082P05AtanValue : QI := ⟨((838642545267 : Rat) / 549755813888), ((209660636317 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2b7e858d9c5fd9c3 : q11EdgeS000G039082P05AtanSeries.lo = N3.frac (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfaf7aeb3a00c2a4 : q11EdgeS000G039082P05AtanSeries.hi = N3.frac (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanSeries_exact : atser q11EdgeS000G039082P05AtanRatio = q11EdgeS000G039082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082P05AtanRatio q11EdgeS000G039082P05AtanDown q11EdgeS000G039082P05AtanUp q11EdgeS000G039082P05AtanH0 q11EdgeS000G039082P05AtanP6 q11EdgeS000G039082P05AtanSeries
    q11EdgeS000G039082P05AtanDown_exact q11EdgeS000G039082P05AtanUp_exact q11EdgeS000G039082P05AtanH0_exact q11EdgeS000G039082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P05AtanDown = N3.frac (49857866313) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082P05AtanUp = N3.frac (24928933157) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G039082P05AtanH0 = N3.frac (993485637265130062510109313447811498219995392041823496392759093258037723523653626587111323117315971891363185921297329392557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2237d76d04847ce
  have hBridge7 : q11EdgeS000G039082P05AtanP6 = N3.frac (235941461442059469374055663976565471388471153035698799229513515746477205065927166276910342952151940680228187109561737564917619681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04c0d5c8b666a61f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49857866313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49857866313 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (49857866313 : Int) * (993485637265130062510109313447811498219995392041823496392759093258037723523653626587111323117315971891363185921297329392557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (49533074086650465593186363360897198780676767719897259987892420612874344432153177807697818796831686141939251482993805988378032403232341 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanH0) = N3.frac (49533074086650465593186363360897198780676767719897259987892420612874344432153177807697818796831686141939251482993805988378032403232341) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49857866313 : Int) * (235941461442059469374055663976565471388471153035698799229513515746477205065927166276910342952151940680228187109561737564917619681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11763537842272045219447385085164051237378221237510834848519712272114480890878883007629117817595373214098323235242878995531652840913475706153 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanP6) = N3.frac (11763537842272045219447385085164051237378221237510834848519712272114480890878883007629117817595373214098323235242878995531652840913475706153) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11763537842272045219447385085164051237378221237510834848519712272114480890878883007629117817595373214098323235242878995531652840913475706153 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11763537842272045219447385085164051237378221237510834848519712272114480890878883007629117817595373214098323235242878995531652840913475706153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanP6) / (13 : Rat)) = N3.frac (11763537842272045219447385085164051237378221237510834848519712272114480890878883007629117817595373214098323235242878995531652840913475706153) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((49533074086650465593186363360897198780676767719897259987892420612874344432153177807697818796831686141939251482993805988378032403232341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11763537842272045219447385085164051237378221237510834848519712272114480890878883007629117817595373214098323235242878995531652840913475706153 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanH0) - ((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanP6) / (13 : Rat))) = N3.frac (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((49533074086650465593186363360897198780676767719897259987892420612874344432153177807697818796831686141939251482993805988378032403232341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11763537842272045219447385085164051237378221237510834848519712272114480890878883007629117817595373214098323235242878995531652840913475706153 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (778463558447068830425617983035002949933783346795743394498534921298362768275263391491141851228351756105996461231991118593236731930528771173052033912605510163113 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanH0) + ((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanP6) / (13 : Rat))) = N3.frac (778463558447068830425617983035002949933783346795743394498534921298362768275263391491141851228351756105996461231991118593236731930528771173052033912605510163113) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24928933157 : Int) * 1099511627776 - (49857866313 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G039082P05AtanUp - q11EdgeS000G039082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((778463558447068830425617983035002949933783346795743394498534921298362768275263391491141851228351756105996461231991118593236731930528771173052033912605510163113 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanH0) + ((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P05AtanUp - q11EdgeS000G039082P05AtanDown)) = N3.frac (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082P05AtanSeries.lo = N3.frac (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b7e858d9c5fd9c3
  have hBridge52 : q11EdgeS000G039082P05AtanSeries.hi = N3.frac (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfaf7aeb3a00c2a4
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanH0) - ((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanP6) / (13 : Rat))) = q11EdgeS000G039082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanH0) + ((q11EdgeS000G039082P05AtanDown * q11EdgeS000G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P05AtanUp - q11EdgeS000G039082P05AtanDown)) = q11EdgeS000G039082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2f69bb6164c53471 : q11EdgeS000G039082P05AtanShifted.lo = N3.frac (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb08e382b5884edf : q11EdgeS000G039082P05AtanShifted.hi = N3.frac (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanShifted_exact : atanS q11EdgeS000G039082P05AtanReduced = q11EdgeS000G039082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082P05AtanReduced q11EdgeS000G039082P05AtanRatio q11EdgeS000G039082P05AtanIndex q11EdgeS000G039082P05AtanSeries q11EdgeS000G039082P05AtanShifted
    q11EdgeS000G039082P05AtanIndex_exact q11EdgeS000G039082P05AtanRatio_exact q11EdgeS000G039082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P05AtanSeries.lo = N3.frac (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b7e858d9c5fd9c3
  have hBridge5 : q11EdgeS000G039082P05AtanSeries.hi = N3.frac (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfaf7aeb3a00c2a4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082P05AtanSeries.lo) = N3.frac (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082P05AtanSeries.hi) = N3.frac (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082P05AtanShifted.lo = N3.frac (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f69bb6164c53471
  have hBridge17 : q11EdgeS000G039082P05AtanShifted.hi = N3.frac (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb08e382b5884edf
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082P05AtanSeries.lo) = q11EdgeS000G039082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082P05AtanSeries.hi) = q11EdgeS000G039082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c38379822525e28d : q11EdgeS000G039082P05AtanPositive.lo = N3.frac (499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a702d441076eb8dc : q11EdgeS000G039082P05AtanPositive.hi = N3.frac (499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P05AtanPositive_exact : atanP q11EdgeS000G039082P05AtanMagnitude = q11EdgeS000G039082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082P05AtanMagnitude q11EdgeS000G039082P05AtanReduced q11EdgeS000G039082P05AtanShifted q11EdgeS000G039082P05AtanPositive
    q11EdgeS000G039082P05AtanReduced_exact q11EdgeS000G039082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P05AtanMagnitude = N3.frac (3826146097626561157213) (173498374925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (173498374925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173498374924999999999 rfl
  have hInt7 : (1 : Int) * 173498374925000000000 < (3826146097626561157213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3652647722701561157212 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082P05AtanShifted.lo = N3.frac (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f69bb6164c53471
  have hBridge24 : q11EdgeS000G039082P05AtanShifted.hi = N3.frac (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb08e382b5884edf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (778463558462693181919949524153067844068898144156015128202573101908412848858188377043934778157053888151829238547646052383499372078120488291326871780563492493993 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P05AtanShifted.hi) = N3.frac (499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (778463558447068821367693844485528130959296831219423941717304568415019934915084941962991565251611840231575741683553743737527840793511944613679346409229216425303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P05AtanShifted.lo) = N3.frac (499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082P05AtanPositive.lo = N3.frac (499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c38379822525e28d
  have hBridge46 : q11EdgeS000G039082P05AtanPositive.hi = N3.frac (499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a702d441076eb8dc
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P05AtanShifted.hi) = q11EdgeS000G039082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P05AtanShifted.lo) = q11EdgeS000G039082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082P05AtanValue_exact : atanI q11EdgeS000G039082P05AtanArgument = q11EdgeS000G039082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082P05AtanArgument q11EdgeS000G039082P05AtanMagnitude q11EdgeS000G039082P05AtanPositive q11EdgeS000G039082P05AtanValue
    q11EdgeS000G039082P05AtanMagnitude_exact q11EdgeS000G039082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P05AtanArgument = N3.frac (3826146097626561157213) (173498374925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (173498374925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173498374924999999999 rfl
  have hInt7 : (0 : Int) * 173498374925000000000 ≤ (3826146097626561157213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3826146097626561157213 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P05AtanPositive.lo = N3.frac (499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c38379822525e28d
  have hBridge10 : q11EdgeS000G039082P05AtanPositive.hi = N3.frac (499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a702d441076eb8dc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1677285090534 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 264351748635484012838028299653662550794976593252158206394242576137715096823258925921323865235810912465701250374935057702834460939732835549808390300316891128901416527748661248 rfl
  have hInt13 : (499849163259840438951182492154329660049252586630949872482753826761362174163267520920354637355253613368900030449859690330911235278650826395064567146380551665106988338747124923 : Int) * 1099511627776 < ((1677285090534 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63314651214919788350291988998780124341909275556752579033034889808707896196848997022491471006012093665102506706233705405188186440510292294829795311379646471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G039082P05AtanPositive.lo) = N3.frac (1677285090534) 1099511627776 := root129_rdn_cert (1677285090534 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1677285090536 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 264351940395286326246206286950825620411538659934212902662411892700907185945632978589108289070286411606144525111759514978267345873480928709234319544153071807319828135344603135 rfl
  have hInt17 : (499849163260138449980199968434349877318545653546177707548907397750712226479516446303235846194435612943035563293790292571762159796871621986682857365614650682715532355184513861 : Int) * 1099511627776 ≤ (1677285090536 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63314459455117474942114001701617054725347208874697882764865573245515807074474944354707047171536594524659231969409248129755301506762199135403866067543465792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G039082P05AtanPositive.hi) = N3.frac (1677285090536) 1099511627776 := root129_rup_cert (1677285090536 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082P05AtanValue.lo = N3.frac (838642545267) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G039082P05AtanValue.hi = N3.frac (209660636317) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677285090534 : Int) * 549755813888 = (838642545267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082P05AtanPositive.lo) = q11EdgeS000G039082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677285090536 : Int) * 137438953472 = (209660636317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082P05AtanPositive.hi) = q11EdgeS000G039082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082P05 : EV := ⟨⟨((-424632266975 : Rat) / 549755813888), ((-849264533947 : Rat) / 1099511627776)⟩, ⟨((468036127925 : Rat) / 1099511627776), ((234018063963 : Rat) / 549755813888)⟩, ⟨((838642545267 : Rat) / 549755813888), ((209660636317 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G039082P05AtU_exact : edge q11EdgeS000G039082P05U q11EdgeS000G039082Y = q11EdgeS000G039082P05 := by
  refine q11Edge082_exact q11EdgeS000G039082P05U q11EdgeS000G039082Y q11EdgeS000G039082P05LogArgument q11EdgeS000G039082P05AtanArgument q11EdgeS000G039082P05LogValue q11EdgeS000G039082P05AtanValue q11EdgeS000G039082P05
    q11EdgeS000G039082P05LogArgument_exact q11EdgeS000G039082P05AtanArgument_exact q11EdgeS000G039082P05LogValue_exact q11EdgeS000G039082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P05U = N3.frac (3826146097626561157213) (2502296042112211122500) := rfl
  have hBridge5 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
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
  have hInt17 : 0 < (2502296042112211122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2502296042112211122499 rfl
  have hInt18 : (0 : Int) * 2502296042112211122500 ≤ (3826146097626561157213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3826146097626561157213 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082P05LogValue.lo = N3.frac (468036127925) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G039082P05LogValue.hi = N3.frac (234018063963) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468036127925 : Int) * (1099511627776 : Int) = (468036127925 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.lo) = N3.frac (468036127925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (234018063963 : Int) * (549755813888 : Int) = (234018063963 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.hi) = N3.frac (234018063963) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082P05AtanValue.lo = N3.frac (838642545267) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G039082P05AtanValue.hi = N3.frac (209660636317) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468036127925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631475499851 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631475499851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3826146097626561157213 : Int) * (-631475499851 : Int) * (2751303594440239496546547138560000 : Int) = (-2416117519501685751485300169075263 : Int) * 2502296042112211122500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2416117519501685751485300169075263) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (838642545267 : Int) * (4298911866312874213353979904 : Int) = (454697246083719531968671875 : Int) * 1000918416844884449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082P05AtanValue.lo) = N3.frac (454697246083719531968671875) (4298911866312874213353979904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2416117519501685751485300169075263 : Int) * 4298911866312874213353979904 + (454697246083719531968671875 : Int) * 2751303594440239496546547138560000) * (2751303594440239496546547138560000 : Int) = (-2125111282008105251025350169075263 : Int) * 2751303594440239496546547138560000 * 4298911866312874213353979904 := rfl
  have hBridge57 : ((q11EdgeS000G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P05AtanValue.lo)) = N3.frac (-2125111282008105251025350169075263) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((234018063963 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315737749925 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.hi) - (1 : Rat)) = N3.frac (-315737749925) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55026071888804789930930942771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3826146097626561157213 : Int) * (-315737749925 : Int) * (55026071888804789930930942771200 : Int) = (-48322350389957192107753472158361 : Int) * 2502296042112211122500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.hi) - (1 : Rat))) = N3.frac (-48322350389957192107753472158361) (55026071888804789930930942771200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074727966578218553338494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (209660636317 : Int) * (1074727966578218553338494976 : Int) = (113674311521065428597578125 : Int) * 1000918416844884449 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082P05AtanValue.hi) = N3.frac (113674311521065428597578125) (1074727966578218553338494976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55026071888804789930930942771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074727966578218553338494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55026071888804789930930942771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48322350389957192107753472158361 : Int) * 1074727966578218553338494976 + (113674311521065428597578125 : Int) * 55026071888804789930930942771200) * (55026071888804789930930942771200 : Int) = (-42502225640078642163557472158361 : Int) * 55026071888804789930930942771200 * 1074727966578218553338494976 := rfl
  have hBridge77 : ((q11EdgeS000G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P05AtanValue.hi)) = N3.frac (-42502225640078642163557472158361) (55026071888804789930930942771200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751303594440239496546547138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-849264533950 : Int) * 2751303594440239496546547138560000 ≤ (-2125111282008105251025350169075263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1375820580570132670525236326694912 rfl
  have hInt80 : (-2125111282008105251025350169075263 : Int) * 1099511627776 < ((-849264533950 : Int)+1) * 2751303594440239496546547138560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1375483013870106826021310811865087 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P05AtanValue.lo))) = N3.frac (-849264533950) 1099511627776 := root129_rdn_cert (-849264533950 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55026071888804789930930942771200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-849264533947 : Int)-1) * 55026071888804789930930942771200 < (-42502225640078642163557472158361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9232649537207582588124438462463 rfl
  have hInt84 : (-42502225640078642163557472158361 : Int) * 1099511627776 ≤ (-849264533947 : Int) * 55026071888804789930930942771200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45793422351597207342806504308736 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P05AtanValue.hi))) = N3.frac (-849264533947) 1099511627776 := root129_rup_cert (-849264533947 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082P05.g.lo = N3.frac (-424632266975) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-849264533950 : Int) * 549755813888 = (-424632266975 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P05AtanValue.lo))) = q11EdgeS000G039082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082P05.g.hi = N3.frac (-849264533947) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-849264533947 : Int) * 1099511627776 = (-849264533947 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P05AtanValue.hi))) = q11EdgeS000G039082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082P05.l.lo = N3.frac (468036127925) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468036127925 : Int) * 1099511627776 = (468036127925 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.lo) = q11EdgeS000G039082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082P05.l.hi = N3.frac (234018063963) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (234018063963 : Int) * 549755813888 = (234018063963 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P05LogValue.hi) = q11EdgeS000G039082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082P05.a.lo = N3.frac (838642545267) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838642545267 : Int) * 549755813888 = (838642545267 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G039082P05AtanValue.lo = q11EdgeS000G039082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082P05.a.hi = N3.frac (209660636317) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209660636317 : Int) * 137438953472 = (209660636317 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G039082P05AtanValue.hi = q11EdgeS000G039082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082P05_exact : edge (q11EdgeS000G039082X - pinnedEdge 5) q11EdgeS000G039082Y = q11EdgeS000G039082P05 := by
  rw [q11EdgeS000G039082P05U_exact]
  exact q11EdgeS000G039082P05AtU_exact

end Li2Lean.P0.Q11Data
end
