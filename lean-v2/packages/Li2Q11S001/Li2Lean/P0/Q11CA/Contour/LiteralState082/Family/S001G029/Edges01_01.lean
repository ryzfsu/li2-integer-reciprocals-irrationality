/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G029.Coordinates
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
def q11EdgeS001G029082P01U : Rat := ((12686905039961392807 : Rat) / 6267793145541902500)
def q11EdgeS001G029082P01LogArgument : Rat := ((161540740958849608143660085075351339249 : Rat) / 39285230915302056574810383319506250000)
def q11EdgeS001G029082P01AtanArgument : Rat := ((1812415005708770401 : Rat) / 109094741250000000)
theorem q11EdgeS001G029082P01U_exact : q11EdgeS001G029082X - pinnedEdge 1 = q11EdgeS001G029082P01U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 32 - (12 : Int) * 12535586291083805000) * (6267793145541902500 : Int) = (12686905039961392807 : Int) * 12535586291083805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G029082X - pinnedEdge 1) = N3.frac (12686905039961392807) (6267793145541902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082P01U = N3.frac (12686905039961392807) (6267793145541902500) := rfl
  have hInt9 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12686905039961392807 : Int) * 6267793145541902500 = (12686905039961392807 : Int) * 6267793145541902500 := rfl
  have hBridge12 : (q11EdgeS001G029082X - pinnedEdge 1) = q11EdgeS001G029082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082P01LogArgument_exact : q11EdgeS001G029082P01U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082P01LogArgument := by
  have hBridge1 : q11EdgeS001G029082P01U = N3.frac (12686905039961392807) (6267793145541902500) := rfl
  have hInt2 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12686905039961392807 : Int) * (12686905039961392807 : Int) * (39285230915302056574810383319506250000 : Int) = (160957559492997790017097585075351339249 : Int) * 6267793145541902500 * 6267793145541902500 := rfl
  have hBridge6 : (q11EdgeS001G029082P01U * q11EdgeS001G029082P01U) = N3.frac (160957559492997790017097585075351339249) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01U ^ 2) = (q11EdgeS001G029082P01U * q11EdgeS001G029082P01U) := pow_two q11EdgeS001G029082P01U
  have hBridge8 : (q11EdgeS001G029082P01U ^ 2) = N3.frac (160957559492997790017097585075351339249) (39285230915302056574810383319506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((160957559492997790017097585075351339249 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 39285230915302056574810383319506250000) * (39285230915302056574810383319506250000 : Int) = (161540740958849608143660085075351339249 : Int) * 39285230915302056574810383319506250000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082P01U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (161540740958849608143660085075351339249) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082P01LogArgument = N3.frac (161540740958849608143660085075351339249) (39285230915302056574810383319506250000) := rfl
  have hInt23 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161540740958849608143660085075351339249 : Int) * 39285230915302056574810383319506250000 = (161540740958849608143660085075351339249 : Int) * 39285230915302056574810383319506250000 := rfl
  have hBridge26 : ((q11EdgeS001G029082P01U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082P01AtanArgument_exact : q11EdgeS001G029082P01U / q11EdgeS001G029082Y = q11EdgeS001G029082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G029082P01U = N3.frac (12686905039961392807) (6267793145541902500) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109094741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12686905039961392807 : Int) * 2507117258216761 * (109094741250000000 : Int) = (1812415005708770401 : Int) * 6267793145541902500 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082P01U / q11EdgeS001G029082Y) = N3.frac (1812415005708770401) (109094741250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082P01AtanArgument = N3.frac (1812415005708770401) (109094741250000000) := rfl
  have hInt10 : (109094741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109094741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812415005708770401 : Int) * 109094741250000000 = (1812415005708770401 : Int) * 109094741250000000 := rfl
  have hBridge13 : (q11EdgeS001G029082P01U / q11EdgeS001G029082Y) = q11EdgeS001G029082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082P01LogK : Int := 2
def q11EdgeS001G029082P01LogDown : Rat := ((282574263447 : Rat) / 274877906944)
def q11EdgeS001G029082P01LogUp : Rat := ((1130297053789 : Rat) / 1099511627776)
def q11EdgeS001G029082P01LogY : Rat := ((7696356503 : Rat) / 557452170391)
theorem q11EdgeS001G029082P01LogK_exact : logRed q11EdgeS001G029082P01LogArgument = q11EdgeS001G029082P01LogK := by
  have hBridge1 : q11EdgeS001G029082P01LogArgument = N3.frac (161540740958849608143660085075351339249) (39285230915302056574810383319506250000) := rfl
  have hInt2 : (39285230915302056574810383319506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1408438220268170603898851831111223249 : Int) * 161540740958849608143660085075351339249 + (-5791493352486874513097602690199697404 : Int) * 39285230915302056574810383319506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082P01LogArgument.num = (161540740958849608143660085075351339249 : Int) ∧ q11EdgeS001G029082P01LogArgument.den = (39285230915302056574810383319506250000 : Nat) := N3.canonical hInt2 (1408438220268170603898851831111223249) (-5791493352486874513097602690199697404) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 161540740958849608143660085075351339249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (161540740958849608143660085075351339249 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 161540740958849608143660085075351339249 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 39285230915302056574810383319506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39285230915302056574810383319506250000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39285230915302056574810383319506250000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161540740958849608143660085075351339249 : Int) * 1 * (157140923661208226299241533278025000000 : Int) = (161540740958849608143660085075351339249 : Int) * 39285230915302056574810383319506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082P01LogArgument / pow2z (2 : Int)) = N3.frac (161540740958849608143660085075351339249) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (161540740958849608143660085075351339249 : Int) * 3 ≤ (4 : Int) * 157140923661208226299241533278025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143941471768284080765985877886045982253 rfl
  have hBridge42 : (q11EdgeS001G029082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt45 : (2 : Int) * 157140923661208226299241533278025000000 ≤ (161540740958849608143660085075351339249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170340375554132371832497188670004017747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 124 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G029082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 161540740958849608143660085075351339249 : Int) - (Nat.log2 39285230915302056574810383319506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G029082P01LogDown_exact : rdn (q11EdgeS001G029082P01LogArgument / pow2z q11EdgeS001G029082P01LogK) = q11EdgeS001G029082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P01LogArgument = N3.frac (161540740958849608143660085075351339249) (39285230915302056574810383319506250000) := rfl
  have hInt10 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161540740958849608143660085075351339249 : Int) * 1 * (157140923661208226299241533278025000000 : Int) = (161540740958849608143660085075351339249 : Int) * 39285230915302056574810383319506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P01LogArgument / pow2z q11EdgeS001G029082P01LogK) = N3.frac (161540740958849608143660085075351339249) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (157140923661208226299241533278025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1130297053788 : Int) * 157140923661208226299241533278025000000 ≤ (161540740958849608143660085075351339249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17211231993562272482779249360887380224 rfl
  have hInt18 : (161540740958849608143660085075351339249 : Int) * 1099511627776 < ((1130297053788 : Int)+1) * 157140923661208226299241533278025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139929691667645953816462283917137619775 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082P01LogArgument / pow2z q11EdgeS001G029082P01LogK)) = N3.frac (1130297053788) 1099511627776 := root129_rdn_cert (1130297053788 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P01LogDown = N3.frac (282574263447) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130297053788 : Int) * 274877906944 = (282574263447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082P01LogArgument / pow2z q11EdgeS001G029082P01LogK)) = q11EdgeS001G029082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P01LogUp_exact : rup (q11EdgeS001G029082P01LogArgument / pow2z q11EdgeS001G029082P01LogK) = q11EdgeS001G029082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P01LogArgument = N3.frac (161540740958849608143660085075351339249) (39285230915302056574810383319506250000) := rfl
  have hInt10 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161540740958849608143660085075351339249 : Int) * 1 * (157140923661208226299241533278025000000 : Int) = (161540740958849608143660085075351339249 : Int) * 39285230915302056574810383319506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P01LogArgument / pow2z q11EdgeS001G029082P01LogK) = N3.frac (161540740958849608143660085075351339249) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (157140923661208226299241533278025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1130297053789 : Int)-1) * 157140923661208226299241533278025000000 < (161540740958849608143660085075351339249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17211231993562272482779249360887380223 rfl
  have hInt18 : (161540740958849608143660085075351339249 : Int) * 1099511627776 ≤ (1130297053789 : Int) * 157140923661208226299241533278025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139929691667645953816462283917137619776 rfl
  have hBridge19 : (rup (q11EdgeS001G029082P01LogArgument / pow2z q11EdgeS001G029082P01LogK)) = N3.frac (1130297053789) 1099511627776 := root129_rup_cert (1130297053789 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P01LogUp = N3.frac (1130297053789) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130297053789 : Int) * 1099511627776 = (1130297053789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082P01LogArgument / pow2z q11EdgeS001G029082P01LogK)) = q11EdgeS001G029082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P01LogY_exact : logCoordinate q11EdgeS001G029082P01LogDown = q11EdgeS001G029082P01LogY := by
  have hBridge1 : q11EdgeS001G029082P01LogDown = N3.frac (282574263447) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((282574263447 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (7696356503 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082P01LogDown - (1 : Rat)) = N3.frac (7696356503) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((282574263447 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (557452170391 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082P01LogDown + (1 : Rat)) = N3.frac (557452170391) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7696356503 : Int) * 274877906944 * (557452170391 : Int) = (7696356503 : Int) * 274877906944 * (557452170391 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082P01LogDown - (1 : Rat)) / (q11EdgeS001G029082P01LogDown + (1 : Rat))) = N3.frac (7696356503) (557452170391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082P01LogDown = ((q11EdgeS001G029082P01LogDown - (1 : Rat)) / (q11EdgeS001G029082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082P01LogDown = N3.frac (7696356503) (557452170391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt23 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7696356503 : Int) * 557452170391 = (7696356503 : Int) * 557452170391 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082P01LogDown = q11EdgeS001G029082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082P01LogH0 : Rat := ((912881187192238854747816441461074892519119333363079091605355121972427694973656972056978805458459101107255614426780187908 : Rat) / 912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315)
def q11EdgeS001G029082P01LogH1 : Rat := ((979264155477859039452503823303648580971109381811333754186503424032686737275835345264432500543177 : Rat) / 2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115)
def q11EdgeS001G029082P01LogH2 : Rat := ((1890798934045789490868874898386648748410354432291913002567722870796056608 : Rat) / 9452707465266011019629809509791875709511172392241824977383926111778659915)
def q11EdgeS001G029082P01LogH3 : Rat := ((869235278169569626498499746565534924035648293325 : Rat) / 6083744858201100267436863544783055133753475450143)
def q11EdgeS001G029082P01LogH4 : Rat := ((310801386376435718320252 : Rat) / 2796776300462728473835929)
def q11EdgeS001G029082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P01LogP1 : Rat := ((59233903421270389009 : Rat) / 310752922273636497092881)
def q11EdgeS001G029082P01LogP2 : Rat := ((3508655314520387896131484909794188002081 : Rat) / 96567378701604766149791484837826271964340880161)
def q11EdgeS001G029082P01LogP3 : Rat := ((207831350038827737408325507657598416240840605906943371527729 : Rat) / 30008595127828606411523204792990081617495785372196269769472781307233841)
def q11EdgeS001G029082P01LogP4 : Rat := ((12310662116112162110476832705360529886777470273234336179147758773907410460330561 : Rat) / 9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921)
def q11EdgeS001G029082P01LogP5 : Rat := ((729208570837679966185189651173198955611421961747261792927391288686489534962873481780874195201204049 : Rat) / 2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401)
def q11EdgeS001G029082P01LogP6 : Rat := ((43193870058961742167543176184077913220562811439583268826782074484185451601021223457497787376030332430174277747415897441 : Rat) / 900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281)
theorem q11EdgeS001G029082P01LogH6_exact : hsum (q11EdgeS001G029082P01LogY ^ 2) 6 0 = q11EdgeS001G029082P01LogH6 := by
  have hBridge1 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt2 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge6 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge8 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082P01LogH5_exact : hsum (q11EdgeS001G029082P01LogY ^ 2) 5 1 = q11EdgeS001G029082P01LogH5 := by
  have hBridge1 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt2 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge6 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge8 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59233903421270389009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 310752922273636497092881 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH6)) = q11EdgeS001G029082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 5 0 q11EdgeS001G029082P01LogH6 q11EdgeS001G029082P01LogH5 q11EdgeS001G029082P01LogH6_exact hBridge32
theorem q11EdgeS001G029082P01LogH4_exact : hsum (q11EdgeS001G029082P01LogY ^ 2) 4 2 = q11EdgeS001G029082P01LogH4 := by
  have hBridge1 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt2 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge6 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge8 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P01LogH4 = N3.frac (310801386376435718320252) (2796776300462728473835929) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59233903421270389009 : Int) * (1 : Int) * (310752922273636497092881 : Int) = (5384900311024580819 : Int) * 310752922273636497092881 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH5) = N3.frac (5384900311024580819) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2796776300462728473835929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 310752922273636497092881 + (5384900311024580819 : Int) * 9) * (2796776300462728473835929 : Int) = (310801386376435718320252 : Int) * 9 * 310752922273636497092881 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH5)) = N3.frac (310801386376435718320252) (2796776300462728473835929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2796776300462728473835929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2796776300462728473835929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310801386376435718320252 : Int) * 2796776300462728473835929 = (310801386376435718320252 : Int) * 2796776300462728473835929 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH5)) = q11EdgeS001G029082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 4 1 q11EdgeS001G029082P01LogH5 q11EdgeS001G029082P01LogH4 q11EdgeS001G029082P01LogH5_exact hBridge32
theorem q11EdgeS001G029082P01LogH3_exact : hsum (q11EdgeS001G029082P01LogY ^ 2) 3 3 = q11EdgeS001G029082P01LogH3 := by
  have hBridge1 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt2 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge6 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge8 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P01LogH3 = N3.frac (869235278169569626498499746565534924035648293325) (6083744858201100267436863544783055133753475450143) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P01LogH4 = N3.frac (310801386376435718320252) (2796776300462728473835929) := rfl
  have hInt19 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2796776300462728473835929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (869106408314442895348123363540436447679067921449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59233903421270389009 : Int) * (310801386376435718320252 : Int) * (869106408314442895348123363540436447679067921449 : Int) = (18409979303818735768054717871210908082910268 : Int) * 310752922273636497092881 * 2796776300462728473835929 := rfl
  have hBridge23 : ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH4) = N3.frac (18409979303818735768054717871210908082910268) (869106408314442895348123363540436447679067921449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (869106408314442895348123363540436447679067921449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6083744858201100267436863544783055133753475450143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 869106408314442895348123363540436447679067921449 + (18409979303818735768054717871210908082910268 : Int) * 7) * (6083744858201100267436863544783055133753475450143 : Int) = (869235278169569626498499746565534924035648293325 : Int) * 7 * 869106408314442895348123363540436447679067921449 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH4)) = N3.frac (869235278169569626498499746565534924035648293325) (6083744858201100267436863544783055133753475450143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6083744858201100267436863544783055133753475450143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6083744858201100267436863544783055133753475450143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (869235278169569626498499746565534924035648293325 : Int) * 6083744858201100267436863544783055133753475450143 = (869235278169569626498499746565534924035648293325 : Int) * 6083744858201100267436863544783055133753475450143 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH4)) = q11EdgeS001G029082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 3 2 q11EdgeS001G029082P01LogH4 q11EdgeS001G029082P01LogH3 q11EdgeS001G029082P01LogH4_exact hBridge32
theorem q11EdgeS001G029082P01LogH2_exact : hsum (q11EdgeS001G029082P01LogY ^ 2) 2 4 = q11EdgeS001G029082P01LogH2 := by
  have hBridge1 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt2 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge6 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge8 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P01LogH2 = N3.frac (1890798934045789490868874898386648748410354432291913002567722870796056608) (9452707465266011019629809509791875709511172392241824977383926111778659915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P01LogH3 = N3.frac (869235278169569626498499746565534924035648293325) (6083744858201100267436863544783055133753475450143) := rfl
  have hInt19 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6083744858201100267436863544783055133753475450143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1890541493053202203925961901958375141902234478448364995476785222355731983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59233903421270389009 : Int) * (869235278169569626498499746565534924035648293325 : Int) * (1890541493053202203925961901958375141902234478448364995476785222355731983 : Int) = (51488198517457388582599285654721301623990768709601418187529688064925 : Int) * 310752922273636497092881 * 6083744858201100267436863544783055133753475450143 := rfl
  have hBridge23 : ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH3) = N3.frac (51488198517457388582599285654721301623990768709601418187529688064925) (1890541493053202203925961901958375141902234478448364995476785222355731983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1890541493053202203925961901958375141902234478448364995476785222355731983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9452707465266011019629809509791875709511172392241824977383926111778659915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1890541493053202203925961901958375141902234478448364995476785222355731983 + (51488198517457388582599285654721301623990768709601418187529688064925 : Int) * 5) * (9452707465266011019629809509791875709511172392241824977383926111778659915 : Int) = (1890798934045789490868874898386648748410354432291913002567722870796056608 : Int) * 5 * 1890541493053202203925961901958375141902234478448364995476785222355731983 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH3)) = N3.frac (1890798934045789490868874898386648748410354432291913002567722870796056608) (9452707465266011019629809509791875709511172392241824977383926111778659915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9452707465266011019629809509791875709511172392241824977383926111778659915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9452707465266011019629809509791875709511172392241824977383926111778659915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1890798934045789490868874898386648748410354432291913002567722870796056608 : Int) * 9452707465266011019629809509791875709511172392241824977383926111778659915 = (1890798934045789490868874898386648748410354432291913002567722870796056608 : Int) * 9452707465266011019629809509791875709511172392241824977383926111778659915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH3)) = q11EdgeS001G029082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 2 3 q11EdgeS001G029082P01LogH3 q11EdgeS001G029082P01LogH2 q11EdgeS001G029082P01LogH3_exact hBridge32
theorem q11EdgeS001G029082P01LogH1_exact : hsum (q11EdgeS001G029082P01LogY ^ 2) 1 5 = q11EdgeS001G029082P01LogH1 := by
  have hBridge1 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt2 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge6 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge8 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P01LogH1 = N3.frac (979264155477859039452503823303648580971109381811333754186503424032686737275835345264432500543177) (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P01LogH2 = N3.frac (1890798934045789490868874898386648748410354432291913002567722870796056608) (9452707465266011019629809509791875709511172392241824977383926111778659915) := rfl
  have hInt19 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9452707465266011019629809509791875709511172392241824977383926111778659915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59233903421270389009 : Int) * (1890798934045789490868874898386648748410354432291913002567722870796056608 : Int) * (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 : Int) = (111999401448309294743818594487024590311909203372672224533716789496104979548342036755345021472 : Int) * 310752922273636497092881 * 9452707465266011019629809509791875709511172392241824977383926111778659915 := rfl
  have hBridge23 : ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH2) = N3.frac (111999401448309294743818594487024590311909203372672224533716789496104979548342036755345021472) (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 + (111999401448309294743818594487024590311909203372672224533716789496104979548342036755345021472 : Int) * 3) * (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 : Int) = (979264155477859039452503823303648580971109381811333754186503424032686737275835345264432500543177 : Int) * 3 * 2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH2)) = N3.frac (979264155477859039452503823303648580971109381811333754186503424032686737275835345264432500543177) (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (979264155477859039452503823303648580971109381811333754186503424032686737275835345264432500543177 : Int) * 2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 = (979264155477859039452503823303648580971109381811333754186503424032686737275835345264432500543177 : Int) * 2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH2)) = q11EdgeS001G029082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 1 4 q11EdgeS001G029082P01LogH2 q11EdgeS001G029082P01LogH1 q11EdgeS001G029082P01LogH2_exact hBridge32
theorem q11EdgeS001G029082P01LogH0_exact : hsum (q11EdgeS001G029082P01LogY ^ 2) 0 6 = q11EdgeS001G029082P01LogH0 := by
  have hBridge1 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt2 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge6 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge8 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P01LogH0 = N3.frac (912881187192238854747816441461074892519119333363079091605355121972427694973656972056978805458459101107255614426780187908) (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P01LogH1 = N3.frac (979264155477859039452503823303648580971109381811333754186503424032686737275835345264432500543177) (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115) := rfl
  have hInt19 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59233903421270389009 : Int) * (979264155477859039452503823303648580971109381811333754186503424032686737275835345264432500543177 : Int) * (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 : Int) = (58005638409487412711330320413320823613518176159332592162059267399600714804943736428991040922201299205277778590741593 : Int) * 310752922273636497092881 * 2937456468229232190473280014127484669142392417823883245885909121729571896888861009683031466565115 := rfl
  have hBridge23 : ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH1) = N3.frac (58005638409487412711330320413320823613518176159332592162059267399600714804943736428991040922201299205277778590741593) (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 + (58005638409487412711330320413320823613518176159332592162059267399600714804943736428991040922201299205277778590741593 : Int) * 1) * (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 : Int) = (912881187192238854747816441461074892519119333363079091605355121972427694973656972056978805458459101107255614426780187908 : Int) * 1 * 912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH1)) = N3.frac (912881187192238854747816441461074892519119333363079091605355121972427694973656972056978805458459101107255614426780187908) (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (912881187192238854747816441461074892519119333363079091605355121972427694973656972056978805458459101107255614426780187908 : Int) * 912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 = (912881187192238854747816441461074892519119333363079091605355121972427694973656972056978805458459101107255614426780187908 : Int) * 912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P01LogY ^ 2) * q11EdgeS001G029082P01LogH1)) = q11EdgeS001G029082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 0 5 q11EdgeS001G029082P01LogH1 q11EdgeS001G029082P01LogH0 q11EdgeS001G029082P01LogH1_exact hBridge32
theorem q11EdgeS001G029082P01LogP0_exact : (q11EdgeS001G029082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P01LogP0 := by
  have hBridge1 : q11EdgeS001G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082P01LogP1_exact : (q11EdgeS001G029082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P01LogP1 := by
  have hBridge1 : q11EdgeS001G029082P01LogP1 = N3.frac (59233903421270389009) (310752922273636497092881) := rfl
  have hBridge2 : q11EdgeS001G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt4 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge8 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge10 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (59233903421270389009 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 1 * 310752922273636497092881 := rfl
  have hBridge15 : (q11EdgeS001G029082P01LogP0 * (q11EdgeS001G029082P01LogY ^ 2)) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59233903421270389009 : Int) * 310752922273636497092881 = (59233903421270389009 : Int) * 310752922273636497092881 := rfl
  have hBridge19 : (q11EdgeS001G029082P01LogP0 * (q11EdgeS001G029082P01LogY ^ 2)) = q11EdgeS001G029082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 0 q11EdgeS001G029082P01LogP0 q11EdgeS001G029082P01LogP1 q11EdgeS001G029082P01LogP0_exact hBridge19
theorem q11EdgeS001G029082P01LogP2_exact : (q11EdgeS001G029082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P01LogP2 := by
  have hBridge1 : q11EdgeS001G029082P01LogP2 = N3.frac (3508655314520387896131484909794188002081) (96567378701604766149791484837826271964340880161) := rfl
  have hBridge2 : q11EdgeS001G029082P01LogP1 = N3.frac (59233903421270389009) (310752922273636497092881) := rfl
  have hBridge3 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt4 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge8 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge10 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge9.trans hBridge8
  have hInt11 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96567378701604766149791484837826271964340880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59233903421270389009 : Int) * (59233903421270389009 : Int) * (96567378701604766149791484837826271964340880161 : Int) = (3508655314520387896131484909794188002081 : Int) * 310752922273636497092881 * 310752922273636497092881 := rfl
  have hBridge15 : (q11EdgeS001G029082P01LogP1 * (q11EdgeS001G029082P01LogY ^ 2)) = N3.frac (3508655314520387896131484909794188002081) (96567378701604766149791484837826271964340880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96567378701604766149791484837826271964340880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96567378701604766149791484837826271964340880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3508655314520387896131484909794188002081 : Int) * 96567378701604766149791484837826271964340880161 = (3508655314520387896131484909794188002081 : Int) * 96567378701604766149791484837826271964340880161 := rfl
  have hBridge19 : (q11EdgeS001G029082P01LogP1 * (q11EdgeS001G029082P01LogY ^ 2)) = q11EdgeS001G029082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 1 q11EdgeS001G029082P01LogP1 q11EdgeS001G029082P01LogP2 q11EdgeS001G029082P01LogP1_exact hBridge19
theorem q11EdgeS001G029082P01LogP3_exact : (q11EdgeS001G029082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P01LogP3 := by
  have hBridge1 : q11EdgeS001G029082P01LogP3 = N3.frac (207831350038827737408325507657598416240840605906943371527729) (30008595127828606411523204792990081617495785372196269769472781307233841) := rfl
  have hBridge2 : q11EdgeS001G029082P01LogP2 = N3.frac (3508655314520387896131484909794188002081) (96567378701604766149791484837826271964340880161) := rfl
  have hBridge3 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt4 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge8 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge10 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge9.trans hBridge8
  have hInt11 : (96567378701604766149791484837826271964340880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30008595127828606411523204792990081617495785372196269769472781307233841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3508655314520387896131484909794188002081 : Int) * (59233903421270389009 : Int) * (30008595127828606411523204792990081617495785372196269769472781307233841 : Int) = (207831350038827737408325507657598416240840605906943371527729 : Int) * 96567378701604766149791484837826271964340880161 * 310752922273636497092881 := rfl
  have hBridge15 : (q11EdgeS001G029082P01LogP2 * (q11EdgeS001G029082P01LogY ^ 2)) = N3.frac (207831350038827737408325507657598416240840605906943371527729) (30008595127828606411523204792990081617495785372196269769472781307233841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30008595127828606411523204792990081617495785372196269769472781307233841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30008595127828606411523204792990081617495785372196269769472781307233841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207831350038827737408325507657598416240840605906943371527729 : Int) * 30008595127828606411523204792990081617495785372196269769472781307233841 = (207831350038827737408325507657598416240840605906943371527729 : Int) * 30008595127828606411523204792990081617495785372196269769472781307233841 := rfl
  have hBridge19 : (q11EdgeS001G029082P01LogP2 * (q11EdgeS001G029082P01LogY ^ 2)) = q11EdgeS001G029082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 2 q11EdgeS001G029082P01LogP2 q11EdgeS001G029082P01LogP3 q11EdgeS001G029082P01LogP2_exact hBridge19
theorem q11EdgeS001G029082P01LogP4_exact : (q11EdgeS001G029082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P01LogP4 := by
  have hBridge1 : q11EdgeS001G029082P01LogP4 = N3.frac (12310662116112162110476832705360529886777470273234336179147758773907410460330561) (9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921) := rfl
  have hBridge2 : q11EdgeS001G029082P01LogP3 = N3.frac (207831350038827737408325507657598416240840605906943371527729) (30008595127828606411523204792990081617495785372196269769472781307233841) := rfl
  have hBridge3 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt4 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge8 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge10 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge9.trans hBridge8
  have hInt11 : (30008595127828606411523204792990081617495785372196269769472781307233841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207831350038827737408325507657598416240840605906943371527729 : Int) * (59233903421270389009 : Int) * (9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921 : Int) = (12310662116112162110476832705360529886777470273234336179147758773907410460330561 : Int) * 30008595127828606411523204792990081617495785372196269769472781307233841 * 310752922273636497092881 := rfl
  have hBridge15 : (q11EdgeS001G029082P01LogP3 * (q11EdgeS001G029082P01LogY ^ 2)) = N3.frac (12310662116112162110476832705360529886777470273234336179147758773907410460330561) (9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12310662116112162110476832705360529886777470273234336179147758773907410460330561 : Int) * 9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921 = (12310662116112162110476832705360529886777470273234336179147758773907410460330561 : Int) * 9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921 := rfl
  have hBridge19 : (q11EdgeS001G029082P01LogP3 * (q11EdgeS001G029082P01LogY ^ 2)) = q11EdgeS001G029082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 3 q11EdgeS001G029082P01LogP3 q11EdgeS001G029082P01LogP4 q11EdgeS001G029082P01LogP3_exact hBridge19
theorem q11EdgeS001G029082P01LogP5_exact : (q11EdgeS001G029082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P01LogP5 := by
  have hBridge1 : q11EdgeS001G029082P01LogP5 = N3.frac (729208570837679966185189651173198955611421961747261792927391288686489534962873481780874195201204049) (2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401) := rfl
  have hBridge2 : q11EdgeS001G029082P01LogP4 = N3.frac (12310662116112162110476832705360529886777470273234336179147758773907410460330561) (9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921) := rfl
  have hBridge3 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt4 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge8 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge10 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge9.trans hBridge8
  have hInt11 : (9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12310662116112162110476832705360529886777470273234336179147758773907410460330561 : Int) * (59233903421270389009 : Int) * (2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401 : Int) = (729208570837679966185189651173198955611421961747261792927391288686489534962873481780874195201204049 : Int) * 9325258629299149811026285759134871965531404501028200780590187688030386974250352411692163385921 * 310752922273636497092881 := rfl
  have hBridge15 : (q11EdgeS001G029082P01LogP4 * (q11EdgeS001G029082P01LogY ^ 2)) = N3.frac (729208570837679966185189651173198955611421961747261792927391288686489534962873481780874195201204049) (2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (729208570837679966185189651173198955611421961747261792927391288686489534962873481780874195201204049 : Int) * 2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401 = (729208570837679966185189651173198955611421961747261792927391288686489534962873481780874195201204049 : Int) * 2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401 := rfl
  have hBridge19 : (q11EdgeS001G029082P01LogP4 * (q11EdgeS001G029082P01LogY ^ 2)) = q11EdgeS001G029082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 4 q11EdgeS001G029082P01LogP4 q11EdgeS001G029082P01LogP5 q11EdgeS001G029082P01LogP4_exact hBridge19
theorem q11EdgeS001G029082P01LogP6_exact : (q11EdgeS001G029082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P01LogP6 := by
  have hBridge1 : q11EdgeS001G029082P01LogP6 = N3.frac (43193870058961742167543176184077913220562811439583268826782074484185451601021223457497787376030332430174277747415897441) (900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281) := rfl
  have hBridge2 : q11EdgeS001G029082P01LogP5 = N3.frac (729208570837679966185189651173198955611421961747261792927391288686489534962873481780874195201204049) (2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401) := rfl
  have hBridge3 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hInt4 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge8 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge10 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge9.trans hBridge8
  have hInt11 : (2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (729208570837679966185189651173198955611421961747261792927391288686489534962873481780874195201204049 : Int) * (59233903421270389009 : Int) * (900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281 : Int) = (43193870058961742167543176184077913220562811439583268826782074484185451601021223457497787376030332430174277747415897441 : Int) * 2897851370012156721698746384573528799033351794244189711152993849857232045266196915303332744182656824787461386184728401 * 310752922273636497092881 := rfl
  have hBridge15 : (q11EdgeS001G029082P01LogP5 * (q11EdgeS001G029082P01LogY ^ 2)) = N3.frac (43193870058961742167543176184077913220562811439583268826782074484185451601021223457497787376030332430174277747415897441) (900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43193870058961742167543176184077913220562811439583268826782074484185451601021223457497787376030332430174277747415897441 : Int) * 900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281 = (43193870058961742167543176184077913220562811439583268826782074484185451601021223457497787376030332430174277747415897441 : Int) * 900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281 := rfl
  have hBridge19 : (q11EdgeS001G029082P01LogP5 * (q11EdgeS001G029082P01LogY ^ 2)) = q11EdgeS001G029082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01LogY ^ 2) 5 q11EdgeS001G029082P01LogP5 q11EdgeS001G029082P01LogP6 q11EdgeS001G029082P01LogP5_exact hBridge19
def q11EdgeS001G029082P01LogPositive : QI := ⟨((1554609091763 : Rat) / 1099511627776), ((1554609091765 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082P01LogPositive_exact : logPos q11EdgeS001G029082P01LogArgument q11EdgeS001G029082P01LogK = q11EdgeS001G029082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082P01LogArgument q11EdgeS001G029082P01LogK q11EdgeS001G029082P01LogDown q11EdgeS001G029082P01LogUp q11EdgeS001G029082P01LogY q11EdgeS001G029082P01LogH0 q11EdgeS001G029082P01LogP6 q11EdgeS001G029082P01LogPositive
    q11EdgeS001G029082P01LogDown_exact q11EdgeS001G029082P01LogUp_exact q11EdgeS001G029082P01LogY_exact q11EdgeS001G029082P01LogH0_exact q11EdgeS001G029082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P01LogDown = N3.frac (282574263447) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G029082P01LogUp = N3.frac (1130297053789) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P01LogY = N3.frac (7696356503) (557452170391) := rfl
  have hBridge7 : q11EdgeS001G029082P01LogH0 = N3.frac (912881187192238854747816441461074892519119333363079091605355121972427694973656972056978805458459101107255614426780187908) (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315) := rfl
  have hBridge8 : q11EdgeS001G029082P01LogP6 = N3.frac (43193870058961742167543176184077913220562811439583268826782074484185451601021223457497787376030332430174277747415897441) (900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (282574263447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282574263446 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (557452170391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557452170390 rfl
  have hInt15 : (0 : Int) * 557452170391 ≤ (7696356503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7696356503 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G029082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7696356503 : Int) * (912881187192238854747816441461074892519119333363079091605355121972427694973656972056978805458459101107255614426780187908 : Int) * (508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 : Int) = (7025859061513347820867629494289262570409550133161958626780207602616852076907805250582018115923383599166361248576810316557297765724 : Int) * 557452170391 * 912823181553829367335105111140661571695505815186919759013193062705028094258852028320549814417536899808050336648189446315 := rfl
  have hBridge21 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0) = N3.frac (7025859061513347820867629494289262570409550133161958626780207602616852076907805250582018115923383599166361248576810316557297765724) (508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7025859061513347820867629494289262570409550133161958626780207602616852076907805250582018115923383599166361248576810316557297765724 : Int) * (508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 : Int) = (14051718123026695641735258988578525140819100266323917253560415205233704153815610501164036231846767198332722497153620633114595531448 : Int) * 1 * 508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) = N3.frac (14051718123026695641735258988578525140819100266323917253560415205233704153815610501164036231846767198332722497153620633114595531448) (508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (501994476894131195270350172519311477332698993621926965302834688040785236245326890516110111769620204531901592026928758848492132845837129112997721014562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7696356503 : Int) * (43193870058961742167543176184077913220562811439583268826782074484185451601021223457497787376030332430174277747415897441 : Int) * (501994476894131195270350172519311477332698993621926965302834688040785236245326890516110111769620204531901592026928758848492132845837129112997721014562871 : Int) = (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823 : Int) * 557452170391 * 900515781545938774775758988581907776584981367957002033791790411055705793597585108009274292605218410259773845019487834168575197556275055613281 := rfl
  have hBridge31 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) = N3.frac (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823) (501994476894131195270350172519311477332698993621926965302834688040785236245326890516110111769620204531901592026928758848492132845837129112997721014562871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (557452170391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7696356503 : Int) * (7696356503 : Int) * (310752922273636497092881 : Int) = (59233903421270389009 : Int) * 557452170391 * 557452170391 := rfl
  have hBridge36 : (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) = N3.frac (59233903421270389009) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G029082P01LogY ^ 2) = (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogY) := pow_two q11EdgeS001G029082P01LogY
  have hBridge38 : (q11EdgeS001G029082P01LogY ^ 2) = N3.frac (59233903421270389009) (310752922273636497092881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 310752922273636497092881 - (59233903421270389009 : Int) * 1) * (310752922273636497092881 : Int) = (310693688370215226703872 : Int) * 1 * 310752922273636497092881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2)) = N3.frac (310693688370215226703872) (310752922273636497092881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (501994476894131195270350172519311477332698993621926965302834688040785236245326890516110111769620204531901592026928758848492132845837129112997721014562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (310752922273636497092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (501898789644773087566633479957899988222979648742513497630413531280647405548324421642714192820906059103988925657404154953900737384588575422920358470090752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (310693688370215226703872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823 : Int) * 310752922273636497092881 * (501898789644773087566633479957899988222979648742513497630413531280647405548324421642714192820906059103988925657404154953900737384588575422920358470090752 : Int) = (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823 : Int) * 501994476894131195270350172519311477332698993621926965302834688040785236245326890516110111769620204531901592026928758848492132845837129112997721014562871 * (310693688370215226703872 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))) = N3.frac (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823) (501898789644773087566633479957899988222979648742513497630413531280647405548324421642714192820906059103988925657404154953900737384588575422920358470090752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (501898789644773087566633479957899988222979648742513497630413531280647405548324421642714192820906059103988925657404154953900737384588575422920358470090752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (250949394822386543783316739978949994111489824371256748815206765640323702774162210821357096410453029551994462828702077476950368692294287711460179235045376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823 : Int) * (250949394822386543783316739978949994111489824371256748815206765640323702774162210821357096410453029551994462828702077476950368692294287711460179235045376 : Int) = (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823 : Int) * 1 * 501898789644773087566633479957899988222979648742513497630413531280647405548324421642714192820906059103988925657404154953900737384588575422920358470090752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2)))) = N3.frac (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823) (250949394822386543783316739978949994111489824371256748815206765640323702774162210821357096410453029551994462828702077476950368692294287711460179235045376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G029082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G029082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G029082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G029082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1130297053789 : Int) * 274877906944 - (282574263447 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G029082P01LogUp - q11EdgeS001G029082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1130297053788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (282574263447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1130297053788 : Int) = (1 : Int) * 1099511627776 * (282574263447 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G029082P01LogUp - q11EdgeS001G029082P01LogDown) / q11EdgeS001G029082P01LogDown) = N3.frac (1) (1130297053788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (250949394822386543783316739978949994111489824371256748815206765640323702774162210821357096410453029551994462828702077476950368692294287711460179235045376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((14051718123026695641735258988578525140819100266323917253560415205233704153815610501164036231846767198332722497153620633114595531448 : Int) * 250949394822386543783316739978949994111489824371256748815206765640323702774162210821357096410453029551994462828702077476950368692294287711460179235045376 - (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823 : Int) * 508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165) * (1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880 : Int) = (34649048663347315887930791827060156744697043742847678115089277995294865561375664167910538124081177387553142925258921737105368415489981745817517235490541 : Int) * 508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 * 250949394822386543783316739978949994111489824371256748815206765640323702774162210821357096410453029551994462828702077476950368692294287711460179235045376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))))) = N3.frac (34649048663347315887930791827060156744697043742847678115089277995294865561375664167910538124081177387553142925258921737105368415489981745817517235490541) (1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G029082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (119661996279900810138376588811373707824463760553005575568774588413392878901558976565054462628580584312436324514723814714884933801791328292589273088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((34649048663347315887930791827060156744697043742847678115089277995294865561375664167910538124081177387553142925258921737105368415489981745817517235490541 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880) * (119661996279900810138376588811373707824463760553005575568774588413392878901558976565054462628580584312436324514723814714884933801791328292589273088000000000000000000000 : Int) = (169191141462990285696006526530299161170858736281819490443370996681710391962536944954011544583907454258515130275241989722336282483973266901824935187178139233666840967517 : Int) * 1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))))) + ((q11EdgeS001G029082P01LogK : Rat) * L2.lo)) = N3.frac (169191141462990285696006526530299161170858736281819490443370996681710391962536944954011544583907454258515130275241989722336282483973266901824935187178139233666840967517) (119661996279900810138376588811373707824463760553005575568774588413392878901558976565054462628580584312436324514723814714884933801791328292589273088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (250949394822386543783316739978949994111489824371256748815206765640323702774162210821357096410453029551994462828702077476950368692294287711460179235045376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((14051718123026695641735258988578525140819100266323917253560415205233704153815610501164036231846767198332722497153620633114595531448 : Int) * 250949394822386543783316739978949994111489824371256748815206765640323702774162210821357096410453029551994462828702077476950368692294287711460179235045376 + (332435422718027197759380239557602772473748267142999482645001399520191071087511454598129239979622355324223595964652533715621408823 : Int) * 508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165) * (1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880 : Int) = (34649048663347315887934116181287337016674637545243254142814015477966295556202114181905740034792052502099124217658717960658610651449628271154673449578771 : Int) * 508855263740400016618228744011479066833268970456510149015867157208022468573227589751403092713488208290327171458711415048837327059165 * 250949394822386543783316739978949994111489824371256748815206765640323702774162210821357096410453029551994462828702077476950368692294287711460179235045376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))))) = N3.frac (34649048663347315887934116181287337016674637545243254142814015477966295556202114181905740034792052502099124217658717960658610651449628271154673449578771) (1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1130297053788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (179249567730276102702369099984964281508207017408040534868004832600231216267258722015255068864609306822853187734787198197821691923067348365328699453603840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((34649048663347315887934116181287337016674637545243254142814015477966295556202114181905740034792052502099124217658717960658610651449628271154673449578771 : Int) * 1130297053788 + (1 : Int) * 1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880) * (179249567730276102702369099984964281508207017408040534868004832600231216267258722015255068864609306822853187734787198197821691923067348365328699453603840 : Int) = (4949864094922488516682649537396287980013035908051529803649697542135973181065713158601877621597753064259434997275587646955246429894102075020693542742933 : Int) * 1254746974111932718916583699894749970557449121856283744076033828201618513870811054106785482052265147759972314143510387384751843461471438557300896175226880 * 1130297053788 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))))) + ((q11EdgeS001G029082P01LogUp - q11EdgeS001G029082P01LogDown) / q11EdgeS001G029082P01LogDown)) = N3.frac (4949864094922488516682649537396287980013035908051529803649697542135973181065713158601877621597753064259434997275587646955246429894102075020693542742933) (179249567730276102702369099984964281508207017408040534868004832600231216267258722015255068864609306822853187734787198197821691923067348365328699453603840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G029082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (179249567730276102702369099984964281508207017408040534868004832600231216267258722015255068864609306822853187734787198197821691923067348365328699453603840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (17094570897128687162625226973053386832066251507572225081253512630484696985936996652150637518368654901776617787817687816412133400255904041798467584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4949864094922488516682649537396287980013035908051529803649697542135973181065713158601877621597753064259434997275587646955246429894102075020693542742933 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 179249567730276102702369099984964281508207017408040534868004832600231216267258722015255068864609306822853187734787198197821691923067348365328699453603840) * (17094570897128687162625226973053386832066251507572225081253512630484696985936996652150637518368654901776617787817687816412133400255904041798467584000000000000000000000 : Int) = (24170163066156593348245820243199041322873947655374718673747680735023785643159700005663216944980596048303932264255743956402181879332450821775391083294159727477060265349 : Int) * 179249567730276102702369099984964281508207017408040534868004832600231216267258722015255068864609306822853187734787198197821691923067348365328699453603840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))))) + ((q11EdgeS001G029082P01LogUp - q11EdgeS001G029082P01LogDown) / q11EdgeS001G029082P01LogDown)) + ((q11EdgeS001G029082P01LogK : Rat) * L2.hi)) = N3.frac (24170163066156593348245820243199041322873947655374718673747680735023785643159700005663216944980596048303932264255743956402181879332450821775391083294159727477060265349) (17094570897128687162625226973053386832066251507572225081253512630484696985936996652150637518368654901776617787817687816412133400255904041798467584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (119661996279900810138376588811373707824463760553005575568774588413392878901558976565054462628580584312436324514723814714884933801791328292589273088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1554609091763 : Int) * 119661996279900810138376588811373707824463760553005575568774588413392878901558976565054462628580584312436324514723814714884933801791328292589273088000000000000000000000 ≤ (169191141462990285696006526530299161170858736281819490443370996681710391962536944954011544583907454258515130275241989722336282483973266901824935187178139233666840967517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7851905141894004737172437850929759158153357545995473956040980099537914344223214900393862507753718051297717217066484962807783902463513707876738747797533470339410952192 rfl
  have hInt114 : (169191141462990285696006526530299161170858736281819490443370996681710391962536944954011544583907454258515130275241989722336282483973266901824935187178139233666840967517 : Int) * 1099511627776 < ((1554609091763 : Int)+1) * 119661996279900810138376588811373707824463760553005575568774588413392878901558976565054462628580584312436324514723814714884933801791328292589273088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111810091138006805401204150960443948666310403007010101612733608313854964557335761664660600120826866261138607297657329752077149899327814584712534340202466529660589047807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))))) + ((q11EdgeS001G029082P01LogK : Rat) * L2.lo))) = N3.frac (1554609091763) 1099511627776 := root129_rdn_cert (1554609091763 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (17094570897128687162625226973053386832066251507572225081253512630484696985936996652150637518368654901776617787817687816412133400255904041798467584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1554609091765 : Int)-1) * 17094570897128687162625226973053386832066251507572225081253512630484696985936996652150637518368654901776617787817687816412133400255904041798467584000000000000000000000 < (24170163066156593348245820243199041322873947655374718673747680735023785643159700005663216944980596048303932264255743956402181879332450821775391083294159727477060265349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656103126165579295189513593150121361223002010271950158241366179958187224788851879563530028075278722455898774682296181393747710676732362522184016447086053129478733823 rfl
  have hInt118 : (24170163066156593348245820243199041322873947655374718673747680735023785643159700005663216944980596048303932264255743956402181879332450821775391083294159727477060265349 : Int) * 1099511627776 ≤ (1554609091765 : Int) * 17094570897128687162625226973053386832066251507572225081253512630484696985936996652150637518368654901776617787817687816412133400255904041798467584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16438467770963107867435713379903265470843249497300274923012146450526509761148144772587107490293376179320719013135391635018385689579171679276283567552913946870521266176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))))) + ((q11EdgeS001G029082P01LogUp - q11EdgeS001G029082P01LogDown) / q11EdgeS001G029082P01LogDown)) + ((q11EdgeS001G029082P01LogK : Rat) * L2.hi))) = N3.frac (1554609091765) 1099511627776 := root129_rup_cert (1554609091765 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G029082P01LogPositive.lo = N3.frac (1554609091763) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G029082P01LogPositive.hi = N3.frac (1554609091765) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1554609091763 : Int) * 1099511627776 = (1554609091763 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))))) + ((q11EdgeS001G029082P01LogK : Rat) * L2.lo))) = q11EdgeS001G029082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1554609091765 : Int) * 1099511627776 = (1554609091765 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P01LogY * q11EdgeS001G029082P01LogP6) / ((1 : Rat) - (q11EdgeS001G029082P01LogY ^ 2))))) + ((q11EdgeS001G029082P01LogUp - q11EdgeS001G029082P01LogDown) / q11EdgeS001G029082P01LogDown)) + ((q11EdgeS001G029082P01LogK : Rat) * L2.hi))) = q11EdgeS001G029082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G029082P01LogValue : QI := ⟨((1554609091763 : Rat) / 1099511627776), ((1554609091765 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082P01LogValue_exact : logI q11EdgeS001G029082P01LogArgument = q11EdgeS001G029082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082P01LogArgument q11EdgeS001G029082P01LogK q11EdgeS001G029082P01LogPositive q11EdgeS001G029082P01LogValue q11EdgeS001G029082P01LogK_exact q11EdgeS001G029082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P01LogArgument = N3.frac (161540740958849608143660085075351339249) (39285230915302056574810383319506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39285230915302056574810383319506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39285230915302056574810383319506249999 rfl
  have hInt7 : (0 : Int) * 39285230915302056574810383319506250000 < (161540740958849608143660085075351339249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161540740958849608143660085075351339248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P01LogPositive.lo = N3.frac (1554609091763) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G029082P01LogPositive.hi = N3.frac (1554609091765) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G029082P01LogValue.lo = N3.frac (1554609091763) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G029082P01LogValue.hi = N3.frac (1554609091765) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1554609091763 : Int) * 1099511627776 = (1554609091763 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G029082P01LogPositive.lo = q11EdgeS001G029082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1554609091765 : Int) * 1099511627776 = (1554609091765 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G029082P01LogPositive.hi = q11EdgeS001G029082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082P01AtanMagnitude : Rat := ((1812415005708770401 : Rat) / 109094741250000000)
def q11EdgeS001G029082P01AtanReduced : Rat := ((109094741250000000 : Rat) / 1812415005708770401)
def q11EdgeS001G029082P01AtanRatio : Rat := ((109094741250000000 : Rat) / 1812415005708770401)
def q11EdgeS001G029082P01AtanDown : Rat := ((66182930595 : Rat) / 1099511627776)
def q11EdgeS001G029082P01AtanUp : Rat := ((16545732649 : Rat) / 274877906944)
def q11EdgeS001G029082P01AtanIndex : Nat := 0
theorem q11EdgeS001G029082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082P01AtanArgument = q11EdgeS001G029082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082P01AtanArgument = N3.frac (1812415005708770401) (109094741250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (109094741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109094741249999999 rfl
  have hInt5 : (0 : Int) * 109094741250000000 ≤ (1812415005708770401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1812415005708770401 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082P01AtanMagnitude = N3.frac (1812415005708770401) (109094741250000000) := rfl
  have hInt8 : (109094741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109094741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1812415005708770401 : Int) * 109094741250000000 = (1812415005708770401 : Int) * 109094741250000000 := rfl
  have hBridge11 : q11EdgeS001G029082P01AtanArgument = q11EdgeS001G029082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082P01AtanMagnitude = q11EdgeS001G029082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G029082P01AtanMagnitude = N3.frac (1812415005708770401) (109094741250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (109094741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109094741249999999 rfl
  have hInt5 : (1 : Int) * 109094741250000000 < (1812415005708770401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1703320264458770400 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (109094741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 109094741250000000 * (1812415005708770401 : Int) = (109094741250000000 : Int) * 1 * (1812415005708770401 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082P01AtanMagnitude) = N3.frac (109094741250000000) (1812415005708770401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082P01AtanReduced = N3.frac (109094741250000000) (1812415005708770401) := rfl
  have hInt14 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (109094741250000000 : Int) * 1812415005708770401 = (109094741250000000 : Int) * 1812415005708770401 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082P01AtanMagnitude) = q11EdgeS001G029082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082P01AtanIndex_exact : atIdx q11EdgeS001G029082P01AtanReduced = q11EdgeS001G029082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G029082P01AtanReduced = N3.frac (109094741250000000) (1812415005708770401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1812415005708770401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1812415005708770400 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (109094741250000000 : Int) * 8 < (1 : Int) * 1812415005708770401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939657075708770400 rfl
  have hBridge13 : q11EdgeS001G029082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082P01AtanIndex]
theorem q11EdgeS001G029082P01AtanRatio_exact : (q11EdgeS001G029082P01AtanReduced - (q11EdgeS001G029082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082P01AtanReduced * ((q11EdgeS001G029082P01AtanIndex : Rat) / 4)) = q11EdgeS001G029082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G029082P01AtanReduced = N3.frac (109094741250000000) (1812415005708770401) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((109094741250000000 : Int) * 1 - (0 : Int) * 1812415005708770401) * (1812415005708770401 : Int) = (109094741250000000 : Int) * 1812415005708770401 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082P01AtanReduced - ((q11EdgeS001G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (109094741250000000) (1812415005708770401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109094741250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1812415005708770401 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082P01AtanReduced * ((q11EdgeS001G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082P01AtanReduced * ((q11EdgeS001G029082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (109094741250000000 : Int) * 1 * (1812415005708770401 : Int) = (109094741250000000 : Int) * 1812415005708770401 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P01AtanReduced - ((q11EdgeS001G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P01AtanReduced * ((q11EdgeS001G029082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (109094741250000000) (1812415005708770401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082P01AtanRatio = N3.frac (109094741250000000) (1812415005708770401) := rfl
  have hInt35 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1812415005708770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (109094741250000000 : Int) * 1812415005708770401 = (109094741250000000 : Int) * 1812415005708770401 := rfl
  have hBridge38 : ((q11EdgeS001G029082P01AtanReduced - ((q11EdgeS001G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P01AtanReduced * ((q11EdgeS001G029082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082P01AtanDown_exact : rdn q11EdgeS001G029082P01AtanRatio = q11EdgeS001G029082P01AtanDown := by
  have hBridge1 : q11EdgeS001G029082P01AtanRatio = N3.frac (109094741250000000) (1812415005708770401) := rfl
  have hInt2 : 0 < (1812415005708770401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66182930595 : Int) * 1812415005708770401 ≤ (109094741250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1428952727826681405 rfl
  have hInt4 : (109094741250000000 : Int) * 1099511627776 < ((66182930595 : Int)+1) * 1812415005708770401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383462277882088995 rfl
  have hBridge5 : (rdn q11EdgeS001G029082P01AtanRatio) = N3.frac (66182930595) 1099511627776 := root129_rdn_cert (66182930595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66182930595 : Int) * 1099511627776 = (66182930595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082P01AtanRatio) = q11EdgeS001G029082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082P01AtanUp_exact : rup q11EdgeS001G029082P01AtanRatio = q11EdgeS001G029082P01AtanUp := by
  have hBridge1 : q11EdgeS001G029082P01AtanRatio = N3.frac (109094741250000000) (1812415005708770401) := rfl
  have hInt2 : 0 < (1812415005708770401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66182930596 : Int)-1) * 1812415005708770401 < (109094741250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1428952727826681404 rfl
  have hInt4 : (109094741250000000 : Int) * 1099511627776 ≤ (66182930596 : Int) * 1812415005708770401 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383462277882088996 rfl
  have hBridge5 : (rup q11EdgeS001G029082P01AtanRatio) = N3.frac (66182930596) 1099511627776 := root129_rup_cert (66182930596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P01AtanUp = N3.frac (16545732649) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66182930596 : Int) * 274877906944 = (16545732649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082P01AtanRatio) = q11EdgeS001G029082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082P01AtanH0 : Rat := ((198593623757895378820267016570161402783815070012314616391242556537270075531406723913741063408435851872733145415488442898977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G029082P01AtanH1 : Rat := ((164114377674845578555473025781054481562835600693661556018371707045843192138319218859356763682393397 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G029082P01AtanH2 : Rat := ((135696123015017340371289279087736953000789835531143151506493538173765513877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G029082P01AtanH3 : Rat := ((16031347967411762185081571790386510317532848521911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G029082P01AtanH4 : Rat := ((13258762393041637638281711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G029082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P01AtanP1 : Rat := ((4380180302142587054025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G029082P01AtanP2 : Rat := ((19185979479277925214741360699075528268700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G029082P01AtanP3 : Rat := ((84038049392445057501573571049351814657207734876893380733426265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G029082P01AtanP4 : Rat := ((368101808579273646374526071754989390727182305767565847391279514862846663810025875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G029082P01AtanP5 : Rat := ((1612352291121995583784005913997506393859285090504951492699724598153082465966716117214293352299720964853515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G029082P01AtanP6 : Rat := ((7062393745687035098263237839314205048691576261128572573236537018674577422388470309043047229449856849074362127282212108633056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G029082P01AtanH6_exact : hsum (-q11EdgeS001G029082P01AtanDown ^ 2) 6 0 = q11EdgeS001G029082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge8 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (-4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082P01AtanH5_exact : hsum (-q11EdgeS001G029082P01AtanDown ^ 2) 5 1 = q11EdgeS001G029082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge8 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (-4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4380180302142587054025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH6)) = q11EdgeS001G029082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P01AtanDown ^ 2) 5 0 q11EdgeS001G029082P01AtanH6 q11EdgeS001G029082P01AtanH5 q11EdgeS001G029082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_055dc3379ed88c8f : q11EdgeS001G029082P01AtanH4 = N3.frac (13258762393041637638281711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanH4_exact : hsum (-q11EdgeS001G029082P01AtanDown ^ 2) 4 2 = q11EdgeS001G029082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge8 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (-4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P01AtanH4 = N3.frac (13258762393041637638281711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_055dc3379ed88c8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4380180302142587054025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4380180302142587054025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH5) = N3.frac (-4380180302142587054025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4380180302142587054025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13258762393041637638281711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH5)) = N3.frac (13258762393041637638281711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13258762393041637638281711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13258762393041637638281711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH5)) = q11EdgeS001G029082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P01AtanDown ^ 2) 4 1 q11EdgeS001G029082P01AtanH5 q11EdgeS001G029082P01AtanH4 q11EdgeS001G029082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_41ee36b8f86b176c : q11EdgeS001G029082P01AtanH3 = N3.frac (16031347967411762185081571790386510317532848521911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanH3_exact : hsum (-q11EdgeS001G029082P01AtanDown ^ 2) 3 3 = q11EdgeS001G029082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge8 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (-4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P01AtanH3 = N3.frac (16031347967411762185081571790386510317532848521911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41ee36b8f86b176c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P01AtanH4 = N3.frac (13258762393041637638281711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_055dc3379ed88c8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4380180302142587054025 : Int) * (13258762393041637638281711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6452863318309987879851624213228985526058492975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH4) = N3.frac (-6452863318309987879851624213228985526058492975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6452863318309987879851624213228985526058492975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16031347967411762185081571790386510317532848521911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH4)) = N3.frac (16031347967411762185081571790386510317532848521911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16031347967411762185081571790386510317532848521911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16031347967411762185081571790386510317532848521911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH4)) = q11EdgeS001G029082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P01AtanDown ^ 2) 3 2 q11EdgeS001G029082P01AtanH4 q11EdgeS001G029082P01AtanH3 q11EdgeS001G029082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_87deeb47c97ab068 : q11EdgeS001G029082P01AtanH2 = N3.frac (135696123015017340371289279087736953000789835531143151506493538173765513877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanH2_exact : hsum (-q11EdgeS001G029082P01AtanDown ^ 2) 2 4 = q11EdgeS001G029082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge8 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (-4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P01AtanH2 = N3.frac (135696123015017340371289279087736953000789835531143151506493538173765513877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87deeb47c97ab068
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P01AtanH3 = N3.frac (16031347967411762185081571790386510317532848521911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41ee36b8f86b176c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4380180302142587054025 : Int) * (16031347967411762185081571790386510317532848521911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-70220194583650601324925693893554543585284905655901653774027865153241775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH3) = N3.frac (-70220194583650601324925693893554543585284905655901653774027865153241775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-70220194583650601324925693893554543585284905655901653774027865153241775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135696123015017340371289279087736953000789835531143151506493538173765513877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH3)) = N3.frac (135696123015017340371289279087736953000789835531143151506493538173765513877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135696123015017340371289279087736953000789835531143151506493538173765513877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135696123015017340371289279087736953000789835531143151506493538173765513877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH3)) = q11EdgeS001G029082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P01AtanDown ^ 2) 2 3 q11EdgeS001G029082P01AtanH3 q11EdgeS001G029082P01AtanH2 q11EdgeS001G029082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cdf7a86409388d8a : q11EdgeS001G029082P01AtanH1 = N3.frac (164114377674845578555473025781054481562835600693661556018371707045843192138319218859356763682393397) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanH1_exact : hsum (-q11EdgeS001G029082P01AtanDown ^ 2) 1 5 = q11EdgeS001G029082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge8 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (-4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P01AtanH1 = N3.frac (164114377674845578555473025781054481562835600693661556018371707045843192138319218859356763682393397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdf7a86409388d8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P01AtanH2 = N3.frac (135696123015017340371289279087736953000789835531143151506493538173765513877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87deeb47c97ab068
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4380180302142587054025 : Int) * (135696123015017340371289279087736953000789835531143151506493538173765513877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-118874697021499262981215198000343753857549175933569089183498918822575582263367830803772337240985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH2) = N3.frac (-118874697021499262981215198000343753857549175933569089183498918822575582263367830803772337240985) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-118874697021499262981215198000343753857549175933569089183498918822575582263367830803772337240985 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164114377674845578555473025781054481562835600693661556018371707045843192138319218859356763682393397 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH2)) = N3.frac (164114377674845578555473025781054481562835600693661556018371707045843192138319218859356763682393397) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164114377674845578555473025781054481562835600693661556018371707045843192138319218859356763682393397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164114377674845578555473025781054481562835600693661556018371707045843192138319218859356763682393397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH2)) = q11EdgeS001G029082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P01AtanDown ^ 2) 1 4 q11EdgeS001G029082P01AtanH2 q11EdgeS001G029082P01AtanH1 q11EdgeS001G029082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27283b535d3f1757 : q11EdgeS001G029082P01AtanH0 = N3.frac (198593623757895378820267016570161402783815070012314616391242556537270075531406723913741063408435851872733145415488442898977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanH0_exact : hsum (-q11EdgeS001G029082P01AtanDown ^ 2) 0 6 = q11EdgeS001G029082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge8 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (-4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P01AtanH0 = N3.frac (198593623757895378820267016570161402783815070012314616391242556537270075531406723913741063408435851872733145415488442898977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27283b535d3f1757
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P01AtanH1 = N3.frac (164114377674845578555473025781054481562835600693661556018371707045843192138319218859356763682393397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdf7a86409388d8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4380180302142587054025 : Int) * (164114377674845578555473025781054481562835600693661556018371707045843192138319218859356763682393397 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-239616854796582583238759674070511539572276035535594096718213916359791363890048072741628794134761147831398826413114090975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH1) = N3.frac (-239616854796582583238759674070511539572276035535594096718213916359791363890048072741628794134761147831398826413114090975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-239616854796582583238759674070511539572276035535594096718213916359791363890048072741628794134761147831398826413114090975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198593623757895378820267016570161402783815070012314616391242556537270075531406723913741063408435851872733145415488442898977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH1)) = N3.frac (198593623757895378820267016570161402783815070012314616391242556537270075531406723913741063408435851872733145415488442898977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198593623757895378820267016570161402783815070012314616391242556537270075531406723913741063408435851872733145415488442898977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198593623757895378820267016570161402783815070012314616391242556537270075531406723913741063408435851872733145415488442898977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P01AtanDown ^ 2)) * q11EdgeS001G029082P01AtanH1)) = q11EdgeS001G029082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P01AtanDown ^ 2) 0 5 q11EdgeS001G029082P01AtanH1 q11EdgeS001G029082P01AtanH0 q11EdgeS001G029082P01AtanH1_exact hBridge33
theorem q11EdgeS001G029082P01AtanP0_exact : (q11EdgeS001G029082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_019e16bb2835fe18 : q11EdgeS001G029082P01AtanP1 = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanP1_exact : (q11EdgeS001G029082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G029082P01AtanP1 = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_019e16bb2835fe18
  have hBridge2 : q11EdgeS001G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge10 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4380180302142587054025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P01AtanP0 * (q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4380180302142587054025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4380180302142587054025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P01AtanP0 * (q11EdgeS001G029082P01AtanDown ^ 2)) = q11EdgeS001G029082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01AtanDown ^ 2) 0 q11EdgeS001G029082P01AtanP0 q11EdgeS001G029082P01AtanP1 q11EdgeS001G029082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_700f263268dab50c : q11EdgeS001G029082P01AtanP2 = N3.frac (19185979479277925214741360699075528268700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanP2_exact : (q11EdgeS001G029082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G029082P01AtanP2 = N3.frac (19185979479277925214741360699075528268700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_700f263268dab50c
  have hBridge2 : q11EdgeS001G029082P01AtanP1 = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_019e16bb2835fe18
  have hBridge3 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge10 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4380180302142587054025 : Int) * (4380180302142587054025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19185979479277925214741360699075528268700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P01AtanP1 * (q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (19185979479277925214741360699075528268700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19185979479277925214741360699075528268700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19185979479277925214741360699075528268700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P01AtanP1 * (q11EdgeS001G029082P01AtanDown ^ 2)) = q11EdgeS001G029082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01AtanDown ^ 2) 1 q11EdgeS001G029082P01AtanP1 q11EdgeS001G029082P01AtanP2 q11EdgeS001G029082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87818f7aa93302e2 : q11EdgeS001G029082P01AtanP3 = N3.frac (84038049392445057501573571049351814657207734876893380733426265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanP3_exact : (q11EdgeS001G029082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G029082P01AtanP3 = N3.frac (84038049392445057501573571049351814657207734876893380733426265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87818f7aa93302e2
  have hBridge2 : q11EdgeS001G029082P01AtanP2 = N3.frac (19185979479277925214741360699075528268700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_700f263268dab50c
  have hBridge3 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge10 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19185979479277925214741360699075528268700625 : Int) * (4380180302142587054025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (84038049392445057501573571049351814657207734876893380733426265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P01AtanP2 * (q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (84038049392445057501573571049351814657207734876893380733426265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84038049392445057501573571049351814657207734876893380733426265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (84038049392445057501573571049351814657207734876893380733426265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P01AtanP2 * (q11EdgeS001G029082P01AtanDown ^ 2)) = q11EdgeS001G029082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01AtanDown ^ 2) 2 q11EdgeS001G029082P01AtanP2 q11EdgeS001G029082P01AtanP3 q11EdgeS001G029082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3de91c2bc6fb4c58 : q11EdgeS001G029082P01AtanP4 = N3.frac (368101808579273646374526071754989390727182305767565847391279514862846663810025875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanP4_exact : (q11EdgeS001G029082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G029082P01AtanP4 = N3.frac (368101808579273646374526071754989390727182305767565847391279514862846663810025875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3de91c2bc6fb4c58
  have hBridge2 : q11EdgeS001G029082P01AtanP3 = N3.frac (84038049392445057501573571049351814657207734876893380733426265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87818f7aa93302e2
  have hBridge3 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge10 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84038049392445057501573571049351814657207734876893380733426265625 : Int) * (4380180302142587054025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (368101808579273646374526071754989390727182305767565847391279514862846663810025875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P01AtanP3 * (q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (368101808579273646374526071754989390727182305767565847391279514862846663810025875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368101808579273646374526071754989390727182305767565847391279514862846663810025875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (368101808579273646374526071754989390727182305767565847391279514862846663810025875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P01AtanP3 * (q11EdgeS001G029082P01AtanDown ^ 2)) = q11EdgeS001G029082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01AtanDown ^ 2) 3 q11EdgeS001G029082P01AtanP3 q11EdgeS001G029082P01AtanP4 q11EdgeS001G029082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f844fada61662ae9 : q11EdgeS001G029082P01AtanP5 = N3.frac (1612352291121995583784005913997506393859285090504951492699724598153082465966716117214293352299720964853515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanP5_exact : (q11EdgeS001G029082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G029082P01AtanP5 = N3.frac (1612352291121995583784005913997506393859285090504951492699724598153082465966716117214293352299720964853515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f844fada61662ae9
  have hBridge2 : q11EdgeS001G029082P01AtanP4 = N3.frac (368101808579273646374526071754989390727182305767565847391279514862846663810025875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3de91c2bc6fb4c58
  have hBridge3 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge10 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368101808579273646374526071754989390727182305767565847391279514862846663810025875390625 : Int) * (4380180302142587054025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1612352291121995583784005913997506393859285090504951492699724598153082465966716117214293352299720964853515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P01AtanP4 * (q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (1612352291121995583784005913997506393859285090504951492699724598153082465966716117214293352299720964853515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1612352291121995583784005913997506393859285090504951492699724598153082465966716117214293352299720964853515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1612352291121995583784005913997506393859285090504951492699724598153082465966716117214293352299720964853515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P01AtanP4 * (q11EdgeS001G029082P01AtanDown ^ 2)) = q11EdgeS001G029082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01AtanDown ^ 2) 4 q11EdgeS001G029082P01AtanP4 q11EdgeS001G029082P01AtanP5 q11EdgeS001G029082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee1aa2a095b8bcaa : q11EdgeS001G029082P01AtanP6 = N3.frac (7062393745687035098263237839314205048691576261128572573236537018674577422388470309043047229449856849074362127282212108633056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanP6_exact : (q11EdgeS001G029082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G029082P01AtanP6 = N3.frac (7062393745687035098263237839314205048691576261128572573236537018674577422388470309043047229449856849074362127282212108633056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee1aa2a095b8bcaa
  have hBridge2 : q11EdgeS001G029082P01AtanP5 = N3.frac (1612352291121995583784005913997506393859285090504951492699724598153082465966716117214293352299720964853515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f844fada61662ae9
  have hBridge3 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66182930595 : Int) * (66182930595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4380180302142587054025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P01AtanDown ^ 2) = (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanDown) := pow_two q11EdgeS001G029082P01AtanDown
  have hBridge10 : (q11EdgeS001G029082P01AtanDown ^ 2) = N3.frac (4380180302142587054025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1612352291121995583784005913997506393859285090504951492699724598153082465966716117214293352299720964853515625 : Int) * (4380180302142587054025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7062393745687035098263237839314205048691576261128572573236537018674577422388470309043047229449856849074362127282212108633056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P01AtanP5 * (q11EdgeS001G029082P01AtanDown ^ 2)) = N3.frac (7062393745687035098263237839314205048691576261128572573236537018674577422388470309043047229449856849074362127282212108633056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7062393745687035098263237839314205048691576261128572573236537018674577422388470309043047229449856849074362127282212108633056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7062393745687035098263237839314205048691576261128572573236537018674577422388470309043047229449856849074362127282212108633056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P01AtanP5 * (q11EdgeS001G029082P01AtanDown ^ 2)) = q11EdgeS001G029082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P01AtanDown ^ 2) 5 q11EdgeS001G029082P01AtanP5 q11EdgeS001G029082P01AtanP6 q11EdgeS001G029082P01AtanP5_exact hBridge19
def q11EdgeS001G029082P01AtanSeries : QI := ⟨((206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Rat) / (1001 * 2 ^ 520)), ((206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G029082P01AtanShifted : QI := ⟨((206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Rat) / (1001 * 2 ^ 520)), ((206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G029082P01AtanPositive : QI := ⟨((494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G029082P01AtanValue : QI := ⟨((1661005653603 : Rat) / 1099511627776), ((1661005653605 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fb00c52c0e44ccdf : q11EdgeS001G029082P01AtanSeries.lo = N3.frac (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf376c6108db940d : q11EdgeS001G029082P01AtanSeries.hi = N3.frac (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanSeries_exact : atser q11EdgeS001G029082P01AtanRatio = q11EdgeS001G029082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082P01AtanRatio q11EdgeS001G029082P01AtanDown q11EdgeS001G029082P01AtanUp q11EdgeS001G029082P01AtanH0 q11EdgeS001G029082P01AtanP6 q11EdgeS001G029082P01AtanSeries
    q11EdgeS001G029082P01AtanDown_exact q11EdgeS001G029082P01AtanUp_exact q11EdgeS001G029082P01AtanH0_exact q11EdgeS001G029082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P01AtanDown = N3.frac (66182930595) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082P01AtanUp = N3.frac (16545732649) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G029082P01AtanH0 = N3.frac (198593623757895378820267016570161402783815070012314616391242556537270075531406723913741063408435851872733145415488442898977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27283b535d3f1757
  have hBridge7 : q11EdgeS001G029082P01AtanP6 = N3.frac (7062393745687035098263237839314205048691576261128572573236537018674577422388470309043047229449856849074362127282212108633056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee1aa2a095b8bcaa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (66182930595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66182930595 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (66182930595 : Int) * (198593623757895378820267016570161402783815070012314616391242556537270075531406723913741063408435851872733145415488442898977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (13143508017778332939732964937030707068389072567940084051925655485116508939665498951499451566362004122002798535989314054407615387501315 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanH0) = N3.frac (13143508017778332939732964937030707068389072567940084051925655485116508939665498951499451566362004122002798535989314054407615387501315) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66182930595 : Int) * (7062393745687035098263237839314205048691576261128572573236537018674577422388470309043047229449856849074362127282212108633056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (467409915105367124499684874959309795135153187251421914985934284025087776436890129591614195653986915874973898663815199963730187969188232421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanP6) = N3.frac (467409915105367124499684874959309795135153187251421914985934284025087776436890129591614195653986915874973898663815199963730187969188232421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (467409915105367124499684874959309795135153187251421914985934284025087776436890129591614195653986915874973898663815199963730187969188232421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (467409915105367124499684874959309795135153187251421914985934284025087776436890129591614195653986915874973898663815199963730187969188232421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanP6) / (13 : Rat)) = N3.frac (467409915105367124499684874959309795135153187251421914985934284025087776436890129591614195653986915874973898663815199963730187969188232421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((13143508017778332939732964937030707068389072567940084051925655485116508939665498951499451566362004122002798535989314054407615387501315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (467409915105367124499684874959309795135153187251421914985934284025087776436890129591614195653986915874973898663815199963730187969188232421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanH0) - ((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanP6) / (13 : Rat))) = N3.frac (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((13143508017778332939732964937030707068389072567940084051925655485116508939665498951499451566362004122002798535989314054407615387501315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (467409915105367124499684874959309795135153187251421914985934284025087776436890129591614195653986915874973898663815199963730187969188232421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (206563840639053611529885394826144337900424055900753354838250546834242428324735975035267435118292787190432083523999583328536983189499918112594958388717098563095 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanH0) + ((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanP6) / (13 : Rat))) = N3.frac (206563840639053611529885394826144337900424055900753354838250546834242428324735975035267435118292787190432083523999583328536983189499918112594958388717098563095) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16545732649 : Int) * 1099511627776 - (66182930595 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G029082P01AtanUp - q11EdgeS001G029082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((206563840639053611529885394826144337900424055900753354838250546834242428324735975035267435118292787190432083523999583328536983189499918112594958388717098563095 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanH0) + ((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P01AtanUp - q11EdgeS001G029082P01AtanDown)) = N3.frac (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082P01AtanSeries.lo = N3.frac (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb00c52c0e44ccdf
  have hBridge52 : q11EdgeS001G029082P01AtanSeries.hi = N3.frac (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf376c6108db940d
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanH0) - ((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanP6) / (13 : Rat))) = q11EdgeS001G029082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanH0) + ((q11EdgeS001G029082P01AtanDown * q11EdgeS001G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P01AtanUp - q11EdgeS001G029082P01AtanDown)) = q11EdgeS001G029082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a5ecfb32c8542c18 : q11EdgeS001G029082P01AtanShifted.lo = N3.frac (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56ff8c34b9e795c0 : q11EdgeS001G029082P01AtanShifted.hi = N3.frac (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanShifted_exact : atanS q11EdgeS001G029082P01AtanReduced = q11EdgeS001G029082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082P01AtanReduced q11EdgeS001G029082P01AtanRatio q11EdgeS001G029082P01AtanIndex q11EdgeS001G029082P01AtanSeries q11EdgeS001G029082P01AtanShifted
    q11EdgeS001G029082P01AtanIndex_exact q11EdgeS001G029082P01AtanRatio_exact q11EdgeS001G029082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P01AtanSeries.lo = N3.frac (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb00c52c0e44ccdf
  have hBridge5 : q11EdgeS001G029082P01AtanSeries.hi = N3.frac (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf376c6108db940d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082P01AtanSeries.lo) = N3.frac (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082P01AtanSeries.hi) = N3.frac (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082P01AtanShifted.lo = N3.frac (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5ecfb32c8542c18
  have hBridge17 : q11EdgeS001G029082P01AtanShifted.hi = N3.frac (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56ff8c34b9e795c0
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082P01AtanSeries.lo) = q11EdgeS001G029082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082P01AtanSeries.hi) = q11EdgeS001G029082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f122f95732e18dda : q11EdgeS001G029082P01AtanPositive.lo = N3.frac (494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2da401f3935ddb8e : q11EdgeS001G029082P01AtanPositive.hi = N3.frac (494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P01AtanPositive_exact : atanP q11EdgeS001G029082P01AtanMagnitude = q11EdgeS001G029082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082P01AtanMagnitude q11EdgeS001G029082P01AtanReduced q11EdgeS001G029082P01AtanShifted q11EdgeS001G029082P01AtanPositive
    q11EdgeS001G029082P01AtanReduced_exact q11EdgeS001G029082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P01AtanMagnitude = N3.frac (1812415005708770401) (109094741250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (109094741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109094741249999999 rfl
  have hInt7 : (1 : Int) * 109094741250000000 < (1812415005708770401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1703320264458770400 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082P01AtanShifted.lo = N3.frac (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5ecfb32c8542c18
  have hBridge24 : q11EdgeS001G029082P01AtanShifted.hi = N3.frac (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56ff8c34b9e795c0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (206563840642178481828751703049757316727447015372807701579058182956252444441320972145826020504033213599598638987130570086589511219018261536249925962308695029271 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P01AtanShifted.hi) = N3.frac (494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (206563840639053539548758468599607164948953312167044904024659710115267520490856235171749863837212830081845952810014538582556588961959123698146011133729305594345 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P01AtanShifted.lo) = N3.frac (494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082P01AtanPositive.lo = N3.frac (494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f122f95732e18dda
  have hBridge46 : q11EdgeS001G029082P01AtanPositive.hi = N3.frac (494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da401f3935ddb8e
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P01AtanShifted.hi) = q11EdgeS001G029082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P01AtanShifted.lo) = q11EdgeS001G029082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082P01AtanValue_exact : atanI q11EdgeS001G029082P01AtanArgument = q11EdgeS001G029082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082P01AtanArgument q11EdgeS001G029082P01AtanMagnitude q11EdgeS001G029082P01AtanPositive q11EdgeS001G029082P01AtanValue
    q11EdgeS001G029082P01AtanMagnitude_exact q11EdgeS001G029082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P01AtanArgument = N3.frac (1812415005708770401) (109094741250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (109094741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109094741249999999 rfl
  have hInt7 : (0 : Int) * 109094741250000000 ≤ (1812415005708770401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1812415005708770401 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P01AtanPositive.lo = N3.frac (494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f122f95732e18dda
  have hBridge10 : q11EdgeS001G029082P01AtanPositive.hi = N3.frac (494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da401f3935ddb8e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1661005653603 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 87073207254752272839496347405348492789813347727770133287317825893031987266761099993145716119632677536220451729305705773570957880537226227836504276924266488901416527748661248 rfl
  have hInt13 : (494997714347254241532515481063179018806875554680799890417691917793908229511694025366666677219543618483528556061965883910595527423102524328453796767676862420791612057008843673 : Int) * 1099511627776 < ((1661005653603 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 240593192595651528348823941247094182347072521081140652139959640053391005753346822950669620122190328594583305351863057334451689499705901616801681334772271111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G029082P01AtanPositive.lo) = N3.frac (1661005653603) 1099511627776 := root129_rdn_cert (1661005653603 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1661005653605 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87080756824332135666336445558826769398987736050379379798988541468402729253320949656979169904657628206976578888247824145014328680391747641064421872403275967319828135344603135 rfl
  have hInt17 : (494997714347552259253421966677443221171819622631569694807704204426407308809472572823473620968329878877452257508296080436919189825857910555617284450357820247030908636922795111 : Int) * 1099511627776 ≤ (1661005653605 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 240585643026071665521983843093615905737898132758531405628288924478020263766786973286836166337165377923827178192920938963008318699851380203573763739293261632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G029082P01AtanPositive.hi) = N3.frac (1661005653605) 1099511627776 := root129_rup_cert (1661005653605 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082P01AtanValue.lo = N3.frac (1661005653603) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G029082P01AtanValue.hi = N3.frac (1661005653605) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661005653603 : Int) * 1099511627776 = (1661005653603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082P01AtanPositive.lo) = q11EdgeS001G029082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661005653605 : Int) * 1099511627776 = (1661005653605 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082P01AtanPositive.hi) = q11EdgeS001G029082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082P01 : EV := ⟨⟨((-224908649007 : Rat) / 549755813888), ((-449817298011 : Rat) / 1099511627776)⟩, ⟨((1554609091763 : Rat) / 2199023255552), ((1554609091765 : Rat) / 2199023255552)⟩, ⟨((1661005653603 : Rat) / 1099511627776), ((1661005653605 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G029082P01AtU_exact : edge q11EdgeS001G029082P01U q11EdgeS001G029082Y = q11EdgeS001G029082P01 := by
  refine q11Edge082_exact q11EdgeS001G029082P01U q11EdgeS001G029082Y q11EdgeS001G029082P01LogArgument q11EdgeS001G029082P01AtanArgument q11EdgeS001G029082P01LogValue q11EdgeS001G029082P01AtanValue q11EdgeS001G029082P01
    q11EdgeS001G029082P01LogArgument_exact q11EdgeS001G029082P01AtanArgument_exact q11EdgeS001G029082P01LogValue_exact q11EdgeS001G029082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P01U = N3.frac (12686905039961392807) (6267793145541902500) := rfl
  have hBridge5 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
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
  have hInt17 : 0 < (6267793145541902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6267793145541902499 rfl
  have hInt18 : (0 : Int) * 6267793145541902500 ≤ (12686905039961392807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12686905039961392807 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082P01LogValue.lo = N3.frac (1554609091763) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G029082P01LogValue.hi = N3.frac (1554609091765) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1554609091763 : Int) * (2199023255552 : Int) = (1554609091763 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.lo) = N3.frac (1554609091763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1554609091765 : Int) * (2199023255552 : Int) = (1554609091765 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.hi) = N3.frac (1554609091765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082P01AtanValue.lo = N3.frac (1661005653603) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G029082P01AtanValue.hi = N3.frac (1661005653605) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1554609091763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644414163789 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.lo) - (1 : Rat)) = N3.frac (-644414163789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (336171289952099146116628480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12686905039961392807 : Int) * (-644414163789 : Int) * (336171289952099146116628480000 : Int) = (-199405397619443184745528401603 : Int) * 6267793145541902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.lo) - (1 : Rat))) = N3.frac (-199405397619443184745528401603) (336171289952099146116628480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (1661005653603 : Int) * (86143893050225406192386048 : Int) = (15855610924528061332078125 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082P01AtanValue.lo) = N3.frac (15855610924528061332078125) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (336171289952099146116628480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-199405397619443184745528401603 : Int) * 86143893050225406192386048 + (15855610924528061332078125 : Int) * 336171289952099146116628480000) * (13783022888036064990781767680000 : Int) = (-5638723554472680761434164465723 : Int) * 336171289952099146116628480000 * 86143893050225406192386048 := rfl
  have hBridge57 : ((q11EdgeS001G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P01AtanValue.lo)) = N3.frac (-5638723554472680761434164465723) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1554609091765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644414163787 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.hi) - (1 : Rat)) = N3.frac (-644414163787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12686905039961392807 : Int) * (-644414163787 : Int) * (13783022888036064990781767680000 : Int) = (-8175621302371796764486741680109 : Int) * 6267793145541902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.hi) - (1 : Rat))) = N3.frac (-8175621302371796764486741680109) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (1661005653605 : Int) * (86143893050225406192386048 : Int) = (15855610924547152911796875 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082P01AtanValue.hi) = N3.frac (15855610924547152911796875) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8175621302371796764486741680109 : Int) * 86143893050225406192386048 + (15855610924547152911796875 : Int) * 13783022888036064990781767680000) * (13783022888036064990781767680000 : Int) = (-5638723554444252298599241680109 : Int) * 13783022888036064990781767680000 * 86143893050225406192386048 := rfl
  have hBridge77 : ((q11EdgeS001G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P01AtanValue.hi)) = N3.frac (-5638723554444252298599241680109) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13783022888036064990781767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-449817298014 : Int) * 13783022888036064990781767680000 ≤ (-5638723554472680761434164465723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4371771811477259386680300797952 rfl
  have hInt80 : (-5638723554472680761434164465723 : Int) * 1099511627776 < ((-449817298014 : Int)+1) * 13783022888036064990781767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9411251076558805604101466882047 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P01AtanValue.lo))) = N3.frac (-449817298014) 1099511627776 := root129_rdn_cert (-449817298014 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13783022888036064990781767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-449817298011 : Int)-1) * 13783022888036064990781767680000 < (-5638723554444252298599241680109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8063151482200600994838181052415 rfl
  have hInt84 : (-5638723554444252298599241680109 : Int) * 1099511627776 ≤ (-449817298011 : Int) * 13783022888036064990781767680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5719871405835463995943586627584 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P01AtanValue.hi))) = N3.frac (-449817298011) 1099511627776 := root129_rup_cert (-449817298011 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082P01.g.lo = N3.frac (-224908649007) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-449817298014 : Int) * 549755813888 = (-224908649007 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P01AtanValue.lo))) = q11EdgeS001G029082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082P01.g.hi = N3.frac (-449817298011) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-449817298011 : Int) * 1099511627776 = (-449817298011 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P01AtanValue.hi))) = q11EdgeS001G029082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082P01.l.lo = N3.frac (1554609091763) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1554609091763 : Int) * 2199023255552 = (1554609091763 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.lo) = q11EdgeS001G029082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082P01.l.hi = N3.frac (1554609091765) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1554609091765 : Int) * 2199023255552 = (1554609091765 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P01LogValue.hi) = q11EdgeS001G029082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082P01.a.lo = N3.frac (1661005653603) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1661005653603 : Int) * 1099511627776 = (1661005653603 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G029082P01AtanValue.lo = q11EdgeS001G029082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082P01.a.hi = N3.frac (1661005653605) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1661005653605 : Int) * 1099511627776 = (1661005653605 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G029082P01AtanValue.hi = q11EdgeS001G029082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082P01_exact : edge (q11EdgeS001G029082X - pinnedEdge 1) q11EdgeS001G029082Y = q11EdgeS001G029082P01 := by
  rw [q11EdgeS001G029082P01U_exact]
  exact q11EdgeS001G029082P01AtU_exact

end Li2Lean.P0.Q11Data
end
