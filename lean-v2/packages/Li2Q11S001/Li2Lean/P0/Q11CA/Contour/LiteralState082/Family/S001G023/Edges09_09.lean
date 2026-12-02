/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082F00U : Rat := ((908509707377659840869 : Rat) / 313242445333504405000)
def q11EdgeS001G023082F00LogArgument : Rat := ((826606593891138127596156836171198402675161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082F00AtanArgument : Rat := ((908509707377659840869 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082F00U_exact : q11EdgeS001G023082X + frequencyEdge 0 = q11EdgeS001G023082F00U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 2 + (1 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (908509707377659840869 : Int) * 313242445333504405000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G023082X + frequencyEdge 0) = N3.frac (908509707377659840869) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082F00U = N3.frac (908509707377659840869) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908509707377659840869 : Int) * 313242445333504405000 = (908509707377659840869 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X + frequencyEdge 0) = q11EdgeS001G023082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082F00LogArgument_exact : q11EdgeS001G023082F00U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082F00LogArgument := by
  have hBridge1 : q11EdgeS001G023082F00U = N3.frac (908509707377659840869) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908509707377659840869 : Int) * (908509707377659840869 : Int) * (98120829558513495592165638154404025000000 : Int) = (825389888399441111889750586171198402675161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082F00U * q11EdgeS001G023082F00U) = N3.frac (825389888399441111889750586171198402675161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00U ^ 2) = (q11EdgeS001G023082F00U * q11EdgeS001G023082F00U) := pow_two q11EdgeS001G023082F00U
  have hBridge8 : (q11EdgeS001G023082F00U ^ 2) = N3.frac (825389888399441111889750586171198402675161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((825389888399441111889750586171198402675161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (826606593891138127596156836171198402675161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082F00U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (826606593891138127596156836171198402675161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082F00LogArgument = N3.frac (826606593891138127596156836171198402675161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (826606593891138127596156836171198402675161 : Int) * 98120829558513495592165638154404025000000 = (826606593891138127596156836171198402675161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082F00U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082F00AtanArgument_exact : q11EdgeS001G023082F00U / q11EdgeS001G023082Y = q11EdgeS001G023082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G023082F00U = N3.frac (908509707377659840869) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908509707377659840869 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (908509707377659840869 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082F00U / q11EdgeS001G023082Y) = N3.frac (908509707377659840869) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082F00AtanArgument = N3.frac (908509707377659840869) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908509707377659840869 : Int) * 34881305762500000000 = (908509707377659840869 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082F00U / q11EdgeS001G023082Y) = q11EdgeS001G023082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082F00LogK : Int := 3
def q11EdgeS001G023082F00LogDown : Rat := ((144729648267 : Rat) / 137438953472)
def q11EdgeS001G023082F00LogUp : Rat := ((1157837186137 : Rat) / 1099511627776)
def q11EdgeS001G023082F00LogY : Rat := ((7290694795 : Rat) / 282168601739)
theorem q11EdgeS001G023082F00LogK_exact : logRed q11EdgeS001G023082F00LogArgument = q11EdgeS001G023082F00LogK := by
  have hBridge1 : q11EdgeS001G023082F00LogArgument = N3.frac (826606593891138127596156836171198402675161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (44568901557278391493317570625225688014441 : Int) * 826606593891138127596156836171198402675161 + (-375465108433083080084139764609491647421632 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082F00LogArgument.num = (826606593891138127596156836171198402675161 : Int) ∧ q11EdgeS001G023082F00LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (44568901557278391493317570625225688014441) (-375465108433083080084139764609491647421632) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 826606593891138127596156836171198402675161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (826606593891138127596156836171198402675161 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 826606593891138127596156836171198402675161 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98120829558513495592165638154404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98120829558513495592165638154404025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98120829558513495592165638154404025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (784966636468107964737325105235232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (826606593891138127596156836171198402675161 : Int) * 1 * (784966636468107964737325105235232200000000 : Int) = (826606593891138127596156836171198402675161 : Int) * 98120829558513495592165638154404025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082F00LogArgument / pow2z (3 : Int)) = N3.frac (826606593891138127596156836171198402675161) (784966636468107964737325105235232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (784966636468107964737325105235232200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784966636468107964737325105235232199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (826606593891138127596156836171198402675161 : Int) * 3 ≤ (4 : Int) * 784966636468107964737325105235232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 660046764199017476160829912427333591974517 rfl
  have hBridge42 : (q11EdgeS001G023082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (784966636468107964737325105235232200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784966636468107964737325105235232199999999 rfl
  have hInt45 : (2 : Int) * 784966636468107964737325105235232200000000 ≤ (826606593891138127596156836171198402675161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909886508737198453313820298043130808025483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G023082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G023082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 826606593891138127596156836171198402675161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G023082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G023082F00LogDown_exact : rdn (q11EdgeS001G023082F00LogArgument / pow2z q11EdgeS001G023082F00LogK) = q11EdgeS001G023082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F00LogArgument = N3.frac (826606593891138127596156836171198402675161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784966636468107964737325105235232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826606593891138127596156836171198402675161 : Int) * 1 * (784966636468107964737325105235232200000000 : Int) = (826606593891138127596156836171198402675161 : Int) * 98120829558513495592165638154404025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F00LogArgument / pow2z q11EdgeS001G023082F00LogK) = N3.frac (826606593891138127596156836171198402675161) (784966636468107964737325105235232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784966636468107964737325105235232200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1157837186136 : Int) * 784966636468107964737325105235232200000000 ≤ (826606593891138127596156836171198402675161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745693219192776683393178317436604872871936 rfl
  have hInt18 : (826606593891138127596156836171198402675161 : Int) * 1099511627776 < ((1157837186136 : Int)+1) * 784966636468107964737325105235232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39273417275331281344146787798627327128063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082F00LogArgument / pow2z q11EdgeS001G023082F00LogK)) = N3.frac (1157837186136) 1099511627776 := root129_rdn_cert (1157837186136 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082F00LogDown = N3.frac (144729648267) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157837186136 : Int) * 137438953472 = (144729648267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082F00LogArgument / pow2z q11EdgeS001G023082F00LogK)) = q11EdgeS001G023082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082F00LogUp_exact : rup (q11EdgeS001G023082F00LogArgument / pow2z q11EdgeS001G023082F00LogK) = q11EdgeS001G023082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F00LogArgument = N3.frac (826606593891138127596156836171198402675161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784966636468107964737325105235232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826606593891138127596156836171198402675161 : Int) * 1 * (784966636468107964737325105235232200000000 : Int) = (826606593891138127596156836171198402675161 : Int) * 98120829558513495592165638154404025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F00LogArgument / pow2z q11EdgeS001G023082F00LogK) = N3.frac (826606593891138127596156836171198402675161) (784966636468107964737325105235232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784966636468107964737325105235232200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1157837186137 : Int)-1) * 784966636468107964737325105235232200000000 < (826606593891138127596156836171198402675161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745693219192776683393178317436604872871935 rfl
  have hInt18 : (826606593891138127596156836171198402675161 : Int) * 1099511627776 ≤ (1157837186137 : Int) * 784966636468107964737325105235232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39273417275331281344146787798627327128064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082F00LogArgument / pow2z q11EdgeS001G023082F00LogK)) = N3.frac (1157837186137) 1099511627776 := root129_rup_cert (1157837186137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082F00LogUp = N3.frac (1157837186137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157837186137 : Int) * 1099511627776 = (1157837186137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082F00LogArgument / pow2z q11EdgeS001G023082F00LogK)) = q11EdgeS001G023082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082F00LogY_exact : logCoordinate q11EdgeS001G023082F00LogDown = q11EdgeS001G023082F00LogY := by
  have hBridge1 : q11EdgeS001G023082F00LogDown = N3.frac (144729648267) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((144729648267 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (7290694795 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082F00LogDown - (1 : Rat)) = N3.frac (7290694795) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((144729648267 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (282168601739 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082F00LogDown + (1 : Rat)) = N3.frac (282168601739) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7290694795 : Int) * 137438953472 * (282168601739 : Int) = (7290694795 : Int) * 137438953472 * (282168601739 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082F00LogDown - (1 : Rat)) / (q11EdgeS001G023082F00LogDown + (1 : Rat))) = N3.frac (7290694795) (282168601739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082F00LogDown = ((q11EdgeS001G023082F00LogDown - (1 : Rat)) / (q11EdgeS001G023082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082F00LogDown = N3.frac (7290694795) (282168601739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt23 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7290694795 : Int) * 282168601739 = (7290694795 : Int) * 282168601739 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082F00LogDown = q11EdgeS001G023082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082F00LogH0 : Rat := ((2217771351846455356121210121633857418137614958112447045773555748052830594924426040137531195259806749786068754129674268 : Rat) / 2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493)
def q11EdgeS001G023082F00LogH1 : Rat := ((9286573047383174982730125142878315910831082741429779874113770279306191605277790368845329998951 : Rat) / 27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533)
def q11EdgeS001G023082F00LogH2 : Rat := ((349939129852239563785733014339831333900738792669033292747667813856087648 : Rat) / 1748861251067245227361602953741787759843566981667933540397079686886138865)
def q11EdgeS001G023082F00LogH3 : Rat := ((627907268814300430777270931137271189520847277759 : Rat) / 4393068537554887741590397607490842510181025890213)
def q11EdgeS001G023082F00LogH4 : Rat := ((876288705956110892893556 : Rat) / 7882292860926896988587979)
def q11EdgeS001G023082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082F00LogP1 : Rat := ((53154230593840092025 : Rat) / 79619119807342393824121)
def q11EdgeS001G023082F00LogP2 : Rat := ((2825372230023126022082086396260468600625 : Rat) / 6339204238895941907056850804460090202281422641)
def q11EdgeS001G023082F00LogP3 : Rat := ((150180487028081450978548924018098455564716683414772972515625 : Rat) / 504721861779868752485311097760977708468561899471265091023688221323561)
def q11EdgeS001G023082F00LogP4 : Rat := ((7982728238185852141162722181807548809604050093127756600960783086911545750390625 : Rat) / 40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881)
def q11EdgeS001G023082F00LogP5 : Rat := ((424315777540489639032208356839014496106023453516582504867184485178158924219401772540716429697265625 : Rat) / 3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601)
def q11EdgeS001G023082F00LogP6 : Rat := ((22554178683991740968038775813788692063608081511524707070782108131425295515360796358561475364934450073197411640869140625 : Rat) / 254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721)
theorem q11EdgeS001G023082F00LogH6_exact : hsum (q11EdgeS001G023082F00LogY ^ 2) 6 0 = q11EdgeS001G023082F00LogH6 := by
  have hBridge1 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt2 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge6 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge8 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082F00LogH5_exact : hsum (q11EdgeS001G023082F00LogY ^ 2) 5 1 = q11EdgeS001G023082F00LogH5 := by
  have hBridge1 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt2 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge6 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge8 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53154230593840092025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79619119807342393824121 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH6)) = q11EdgeS001G023082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 5 0 q11EdgeS001G023082F00LogH6 q11EdgeS001G023082F00LogH5 q11EdgeS001G023082F00LogH6_exact hBridge32
theorem q11EdgeS001G023082F00LogH4_exact : hsum (q11EdgeS001G023082F00LogY ^ 2) 4 2 = q11EdgeS001G023082F00LogH4 := by
  have hBridge1 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt2 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge6 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge8 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F00LogH4 = N3.frac (876288705956110892893556) (7882292860926896988587979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (875810317880766332065331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53154230593840092025 : Int) * (1 : Int) * (875810317880766332065331 : Int) = (53154230593840092025 : Int) * 79619119807342393824121 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH5) = N3.frac (53154230593840092025) (875810317880766332065331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875810317880766332065331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7882292860926896988587979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 875810317880766332065331 + (53154230593840092025 : Int) * 9) * (7882292860926896988587979 : Int) = (876288705956110892893556 : Int) * 9 * 875810317880766332065331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH5)) = N3.frac (876288705956110892893556) (7882292860926896988587979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7882292860926896988587979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7882292860926896988587979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (876288705956110892893556 : Int) * 7882292860926896988587979 = (876288705956110892893556 : Int) * 7882292860926896988587979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH5)) = q11EdgeS001G023082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 4 1 q11EdgeS001G023082F00LogH5 q11EdgeS001G023082F00LogH4 q11EdgeS001G023082F00LogH5_exact hBridge32
theorem q11EdgeS001G023082F00LogH3_exact : hsum (q11EdgeS001G023082F00LogY ^ 2) 3 3 = q11EdgeS001G023082F00LogH3 := by
  have hBridge1 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt2 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge6 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge8 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F00LogH3 = N3.frac (627907268814300430777270931137271189520847277759) (4393068537554887741590397607490842510181025890213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F00LogH4 = N3.frac (876288705956110892893556) (7882292860926896988587979) := rfl
  have hInt19 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7882292860926896988587979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (627581219650698248798628229641548930025860841459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53154230593840092025 : Int) * (876288705956110892893556 : Int) * (627581219650698248798628229641548930025860841459 : Int) = (46578451943168854091814499388894213569490900 : Int) * 79619119807342393824121 * 7882292860926896988587979 := rfl
  have hBridge23 : ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH4) = N3.frac (46578451943168854091814499388894213569490900) (627581219650698248798628229641548930025860841459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (627581219650698248798628229641548930025860841459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4393068537554887741590397607490842510181025890213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 627581219650698248798628229641548930025860841459 + (46578451943168854091814499388894213569490900 : Int) * 7) * (4393068537554887741590397607490842510181025890213 : Int) = (627907268814300430777270931137271189520847277759 : Int) * 7 * 627581219650698248798628229641548930025860841459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH4)) = N3.frac (627907268814300430777270931137271189520847277759) (4393068537554887741590397607490842510181025890213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4393068537554887741590397607490842510181025890213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4393068537554887741590397607490842510181025890213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (627907268814300430777270931137271189520847277759 : Int) * 4393068537554887741590397607490842510181025890213 = (627907268814300430777270931137271189520847277759 : Int) * 4393068537554887741590397607490842510181025890213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH4)) = q11EdgeS001G023082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 3 2 q11EdgeS001G023082F00LogH4 q11EdgeS001G023082F00LogH3 q11EdgeS001G023082F00LogH4_exact hBridge32
theorem q11EdgeS001G023082F00LogH2_exact : hsum (q11EdgeS001G023082F00LogY ^ 2) 2 4 = q11EdgeS001G023082F00LogH2 := by
  have hBridge1 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt2 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge6 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge8 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F00LogH2 = N3.frac (349939129852239563785733014339831333900738792669033292747667813856087648) (1748861251067245227361602953741787759843566981667933540397079686886138865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F00LogH3 = N3.frac (627907268814300430777270931137271189520847277759) (4393068537554887741590397607490842510181025890213) := rfl
  have hInt19 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4393068537554887741590397607490842510181025890213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349772250213449045472320590748357551968713396333586708079415937377227773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53154230593840092025 : Int) * (627907268814300430777270931137271189520847277759 : Int) * (349772250213449045472320590748357551968713396333586708079415937377227773 : Int) = (33375927758103662682484718294756386405079267089316933650375295771975 : Int) * 79619119807342393824121 * 4393068537554887741590397607490842510181025890213 := rfl
  have hBridge23 : ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH3) = N3.frac (33375927758103662682484718294756386405079267089316933650375295771975) (349772250213449045472320590748357551968713396333586708079415937377227773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349772250213449045472320590748357551968713396333586708079415937377227773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1748861251067245227361602953741787759843566981667933540397079686886138865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 349772250213449045472320590748357551968713396333586708079415937377227773 + (33375927758103662682484718294756386405079267089316933650375295771975 : Int) * 5) * (1748861251067245227361602953741787759843566981667933540397079686886138865 : Int) = (349939129852239563785733014339831333900738792669033292747667813856087648 : Int) * 5 * 349772250213449045472320590748357551968713396333586708079415937377227773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH3)) = N3.frac (349939129852239563785733014339831333900738792669033292747667813856087648) (1748861251067245227361602953741787759843566981667933540397079686886138865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1748861251067245227361602953741787759843566981667933540397079686886138865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1748861251067245227361602953741787759843566981667933540397079686886138865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349939129852239563785733014339831333900738792669033292747667813856087648 : Int) * 1748861251067245227361602953741787759843566981667933540397079686886138865 = (349939129852239563785733014339831333900738792669033292747667813856087648 : Int) * 1748861251067245227361602953741787759843566981667933540397079686886138865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH3)) = q11EdgeS001G023082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 2 3 q11EdgeS001G023082F00LogH3 q11EdgeS001G023082F00LogH2 q11EdgeS001G023082F00LogH3_exact hBridge32
theorem q11EdgeS001G023082F00LogH1_exact : hsum (q11EdgeS001G023082F00LogY ^ 2) 1 5 = q11EdgeS001G023082F00LogH1 := by
  have hBridge1 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt2 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge6 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge8 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F00LogH1 = N3.frac (9286573047383174982730125142878315910831082741429779874113770279306191605277790368845329998951) (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F00LogH2 = N3.frac (349939129852239563785733014339831333900738792669033292747667813856087648) (1748861251067245227361602953741787759843566981667933540397079686886138865) := rfl
  have hInt19 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1748861251067245227361602953741787759843566981667933540397079686886138865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53154230593840092025 : Int) * (349939129852239563785733014339831333900738792669033292747667813856087648 : Int) * (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 : Int) = (3720149040394738572633778114735648700202550180409067274886598574873497885276139798957161440 : Int) * 79619119807342393824121 * 1748861251067245227361602953741787759843566981667933540397079686886138865 := rfl
  have hBridge23 : ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH2) = N3.frac (3720149040394738572633778114735648700202550180409067274886598574873497885276139798957161440) (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 + (3720149040394738572633778114735648700202550180409067274886598574873497885276139798957161440 : Int) * 3) * (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 : Int) = (9286573047383174982730125142878315910831082741429779874113770279306191605277790368845329998951 : Int) * 3 * 27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH2)) = N3.frac (9286573047383174982730125142878315910831082741429779874113770279306191605277790368845329998951) (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9286573047383174982730125142878315910831082741429779874113770279306191605277790368845329998951 : Int) * 27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 = (9286573047383174982730125142878315910831082741429779874113770279306191605277790368845329998951 : Int) * 27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH2)) = q11EdgeS001G023082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 1 4 q11EdgeS001G023082F00LogH2 q11EdgeS001G023082F00LogH1 q11EdgeS001G023082F00LogH2_exact hBridge32
theorem q11EdgeS001G023082F00LogH0_exact : hsum (q11EdgeS001G023082F00LogY ^ 2) 0 6 = q11EdgeS001G023082F00LogH0 := by
  have hBridge1 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt2 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge6 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge8 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F00LogH0 = N3.frac (2217771351846455356121210121633857418137614958112447045773555748052830594924426040137531195259806749786068754129674268) (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F00LogH1 = N3.frac (9286573047383174982730125142878315910831082741429779874113770279306191605277790368845329998951) (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533) := rfl
  have hInt19 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53154230593840092025 : Int) * (9286573047383174982730125142878315910831082741429779874113770279306191605277790368845329998951 : Int) * (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 : Int) = (493620645187145574217192416954472166523600257051940917679064152112619806993903659187835013513910672298554993465775 : Int) * 79619119807342393824121 * 27848558695028340732472474094290740786392640573748112420516651042193954322177542687139118512533 := rfl
  have hBridge23 : ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH1) = N3.frac (493620645187145574217192416954472166523600257051940917679064152112619806993903659187835013513910672298554993465775) (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 + (493620645187145574217192416954472166523600257051940917679064152112619806993903659187835013513910672298554993465775 : Int) * 1) * (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 : Int) = (2217771351846455356121210121633857418137614958112447045773555748052830594924426040137531195259806749786068754129674268 : Int) * 1 * 2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH1)) = N3.frac (2217771351846455356121210121633857418137614958112447045773555748052830594924426040137531195259806749786068754129674268) (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2217771351846455356121210121633857418137614958112447045773555748052830594924426040137531195259806749786068754129674268 : Int) * 2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 = (2217771351846455356121210121633857418137614958112447045773555748052830594924426040137531195259806749786068754129674268 : Int) * 2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082F00LogY ^ 2) * q11EdgeS001G023082F00LogH1)) = q11EdgeS001G023082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 0 5 q11EdgeS001G023082F00LogH1 q11EdgeS001G023082F00LogH0 q11EdgeS001G023082F00LogH1_exact hBridge32
theorem q11EdgeS001G023082F00LogP0_exact : (q11EdgeS001G023082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082F00LogP0 := by
  have hBridge1 : q11EdgeS001G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082F00LogP1_exact : (q11EdgeS001G023082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082F00LogP1 := by
  have hBridge1 : q11EdgeS001G023082F00LogP1 = N3.frac (53154230593840092025) (79619119807342393824121) := rfl
  have hBridge2 : q11EdgeS001G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt4 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge8 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge10 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53154230593840092025 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 1 * 79619119807342393824121 := rfl
  have hBridge15 : (q11EdgeS001G023082F00LogP0 * (q11EdgeS001G023082F00LogY ^ 2)) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53154230593840092025 : Int) * 79619119807342393824121 = (53154230593840092025 : Int) * 79619119807342393824121 := rfl
  have hBridge19 : (q11EdgeS001G023082F00LogP0 * (q11EdgeS001G023082F00LogY ^ 2)) = q11EdgeS001G023082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 0 q11EdgeS001G023082F00LogP0 q11EdgeS001G023082F00LogP1 q11EdgeS001G023082F00LogP0_exact hBridge19
theorem q11EdgeS001G023082F00LogP2_exact : (q11EdgeS001G023082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082F00LogP2 := by
  have hBridge1 : q11EdgeS001G023082F00LogP2 = N3.frac (2825372230023126022082086396260468600625) (6339204238895941907056850804460090202281422641) := rfl
  have hBridge2 : q11EdgeS001G023082F00LogP1 = N3.frac (53154230593840092025) (79619119807342393824121) := rfl
  have hBridge3 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt4 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge8 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge10 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge9.trans hBridge8
  have hInt11 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6339204238895941907056850804460090202281422641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53154230593840092025 : Int) * (53154230593840092025 : Int) * (6339204238895941907056850804460090202281422641 : Int) = (2825372230023126022082086396260468600625 : Int) * 79619119807342393824121 * 79619119807342393824121 := rfl
  have hBridge15 : (q11EdgeS001G023082F00LogP1 * (q11EdgeS001G023082F00LogY ^ 2)) = N3.frac (2825372230023126022082086396260468600625) (6339204238895941907056850804460090202281422641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6339204238895941907056850804460090202281422641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6339204238895941907056850804460090202281422641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2825372230023126022082086396260468600625 : Int) * 6339204238895941907056850804460090202281422641 = (2825372230023126022082086396260468600625 : Int) * 6339204238895941907056850804460090202281422641 := rfl
  have hBridge19 : (q11EdgeS001G023082F00LogP1 * (q11EdgeS001G023082F00LogY ^ 2)) = q11EdgeS001G023082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 1 q11EdgeS001G023082F00LogP1 q11EdgeS001G023082F00LogP2 q11EdgeS001G023082F00LogP1_exact hBridge19
theorem q11EdgeS001G023082F00LogP3_exact : (q11EdgeS001G023082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082F00LogP3 := by
  have hBridge1 : q11EdgeS001G023082F00LogP3 = N3.frac (150180487028081450978548924018098455564716683414772972515625) (504721861779868752485311097760977708468561899471265091023688221323561) := rfl
  have hBridge2 : q11EdgeS001G023082F00LogP2 = N3.frac (2825372230023126022082086396260468600625) (6339204238895941907056850804460090202281422641) := rfl
  have hBridge3 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt4 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge8 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge10 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge9.trans hBridge8
  have hInt11 : (6339204238895941907056850804460090202281422641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504721861779868752485311097760977708468561899471265091023688221323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2825372230023126022082086396260468600625 : Int) * (53154230593840092025 : Int) * (504721861779868752485311097760977708468561899471265091023688221323561 : Int) = (150180487028081450978548924018098455564716683414772972515625 : Int) * 6339204238895941907056850804460090202281422641 * 79619119807342393824121 := rfl
  have hBridge15 : (q11EdgeS001G023082F00LogP2 * (q11EdgeS001G023082F00LogY ^ 2)) = N3.frac (150180487028081450978548924018098455564716683414772972515625) (504721861779868752485311097760977708468561899471265091023688221323561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504721861779868752485311097760977708468561899471265091023688221323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504721861779868752485311097760977708468561899471265091023688221323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150180487028081450978548924018098455564716683414772972515625 : Int) * 504721861779868752485311097760977708468561899471265091023688221323561 = (150180487028081450978548924018098455564716683414772972515625 : Int) * 504721861779868752485311097760977708468561899471265091023688221323561 := rfl
  have hBridge19 : (q11EdgeS001G023082F00LogP2 * (q11EdgeS001G023082F00LogY ^ 2)) = q11EdgeS001G023082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 2 q11EdgeS001G023082F00LogP2 q11EdgeS001G023082F00LogP3 q11EdgeS001G023082F00LogP2_exact hBridge19
theorem q11EdgeS001G023082F00LogP4_exact : (q11EdgeS001G023082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082F00LogP4 := by
  have hBridge1 : q11EdgeS001G023082F00LogP4 = N3.frac (7982728238185852141162722181807548809604050093127756600960783086911545750390625) (40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881) := rfl
  have hBridge2 : q11EdgeS001G023082F00LogP3 = N3.frac (150180487028081450978548924018098455564716683414772972515625) (504721861779868752485311097760977708468561899471265091023688221323561) := rfl
  have hBridge3 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt4 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge8 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge10 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge9.trans hBridge8
  have hInt11 : (504721861779868752485311097760977708468561899471265091023688221323561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150180487028081450978548924018098455564716683414772972515625 : Int) * (53154230593840092025 : Int) * (40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881 : Int) = (7982728238185852141162722181807548809604050093127756600960783086911545750390625 : Int) * 504721861779868752485311097760977708468561899471265091023688221323561 * 79619119807342393824121 := rfl
  have hBridge15 : (q11EdgeS001G023082F00LogP3 * (q11EdgeS001G023082F00LogY ^ 2)) = N3.frac (7982728238185852141162722181807548809604050093127756600960783086911545750390625) (40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7982728238185852141162722181807548809604050093127756600960783086911545750390625 : Int) * 40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881 = (7982728238185852141162722181807548809604050093127756600960783086911545750390625 : Int) * 40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881 := rfl
  have hBridge19 : (q11EdgeS001G023082F00LogP3 * (q11EdgeS001G023082F00LogY ^ 2)) = q11EdgeS001G023082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 3 q11EdgeS001G023082F00LogP3 q11EdgeS001G023082F00LogP4 q11EdgeS001G023082F00LogP3_exact hBridge19
theorem q11EdgeS001G023082F00LogP5_exact : (q11EdgeS001G023082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082F00LogP5 := by
  have hBridge1 : q11EdgeS001G023082F00LogP5 = N3.frac (424315777540489639032208356839014496106023453516582504867184485178158924219401772540716429697265625) (3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601) := rfl
  have hBridge2 : q11EdgeS001G023082F00LogP4 = N3.frac (7982728238185852141162722181807548809604050093127756600960783086911545750390625) (40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881) := rfl
  have hBridge3 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt4 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge8 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge10 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge9.trans hBridge8
  have hInt11 : (40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7982728238185852141162722181807548809604050093127756600960783086911545750390625 : Int) * (53154230593840092025 : Int) * (3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601 : Int) = (424315777540489639032208356839014496106023453516582504867184485178158924219401772540716429697265625 : Int) * 40185510382436278113235893353954892909657490005408531631337158791044667131569325666867414881 * 79619119807342393824121 := rfl
  have hBridge15 : (q11EdgeS001G023082F00LogP4 * (q11EdgeS001G023082F00LogY ^ 2)) = N3.frac (424315777540489639032208356839014496106023453516582504867184485178158924219401772540716429697265625) (3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (424315777540489639032208356839014496106023453516582504867184485178158924219401772540716429697265625 : Int) * 3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601 = (424315777540489639032208356839014496106023453516582504867184485178158924219401772540716429697265625 : Int) * 3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601 := rfl
  have hBridge19 : (q11EdgeS001G023082F00LogP4 * (q11EdgeS001G023082F00LogY ^ 2)) = q11EdgeS001G023082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 4 q11EdgeS001G023082F00LogP4 q11EdgeS001G023082F00LogP5 q11EdgeS001G023082F00LogP4_exact hBridge19
theorem q11EdgeS001G023082F00LogP6_exact : (q11EdgeS001G023082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082F00LogP6 := by
  have hBridge1 : q11EdgeS001G023082F00LogP6 = N3.frac (22554178683991740968038775813788692063608081511524707070782108131425295515360796358561475364934450073197411640869140625) (254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721) := rfl
  have hBridge2 : q11EdgeS001G023082F00LogP5 = N3.frac (424315777540489639032208356839014496106023453516582504867184485178158924219401772540716429697265625) (3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601) := rfl
  have hBridge3 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hInt4 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge8 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge10 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge9.trans hBridge8
  have hInt11 : (3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (424315777540489639032208356839014496106023453516582504867184485178158924219401772540716429697265625 : Int) * (53154230593840092025 : Int) * (254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721 : Int) = (22554178683991740968038775813788692063608081511524707070782108131425295515360796358561475364934450073197411640869140625 : Int) * 3199534965658395686214997011857002808039092868478203614510644565513301551396005968944218413053813620654791052144601 * 79619119807342393824121 := rfl
  have hBridge15 : (q11EdgeS001G023082F00LogP5 * (q11EdgeS001G023082F00LogY ^ 2)) = N3.frac (22554178683991740968038775813788692063608081511524707070782108131425295515360796358561475364934450073197411640869140625) (254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22554178683991740968038775813788692063608081511524707070782108131425295515360796358561475364934450073197411640869140625 : Int) * 254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721 = (22554178683991740968038775813788692063608081511524707070782108131425295515360796358561475364934450073197411640869140625 : Int) * 254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721 := rfl
  have hBridge19 : (q11EdgeS001G023082F00LogP5 * (q11EdgeS001G023082F00LogY ^ 2)) = q11EdgeS001G023082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00LogY ^ 2) 5 q11EdgeS001G023082F00LogP5 q11EdgeS001G023082F00LogP6 q11EdgeS001G023082F00LogP5_exact hBridge19
def q11EdgeS001G023082F00LogPositive : QI := ⟨((2343201341503 : Rat) / 1099511627776), ((2343201341505 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082F00LogPositive_exact : logPos q11EdgeS001G023082F00LogArgument q11EdgeS001G023082F00LogK = q11EdgeS001G023082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082F00LogArgument q11EdgeS001G023082F00LogK q11EdgeS001G023082F00LogDown q11EdgeS001G023082F00LogUp q11EdgeS001G023082F00LogY q11EdgeS001G023082F00LogH0 q11EdgeS001G023082F00LogP6 q11EdgeS001G023082F00LogPositive
    q11EdgeS001G023082F00LogDown_exact q11EdgeS001G023082F00LogUp_exact q11EdgeS001G023082F00LogY_exact q11EdgeS001G023082F00LogH0_exact q11EdgeS001G023082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F00LogDown = N3.frac (144729648267) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G023082F00LogUp = N3.frac (1157837186137) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082F00LogY = N3.frac (7290694795) (282168601739) := rfl
  have hBridge7 : q11EdgeS001G023082F00LogH0 = N3.frac (2217771351846455356121210121633857418137614958112447045773555748052830594924426040137531195259806749786068754129674268) (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493) := rfl
  have hBridge8 : q11EdgeS001G023082F00LogP6 = N3.frac (22554178683991740968038775813788692063608081511524707070782108131425295515360796358561475364934450073197411640869140625) (254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (144729648267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144729648266 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (282168601739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282168601738 rfl
  have hInt15 : (0 : Int) * 282168601739 ≤ (7290694795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7290694795 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G023082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7290694795 : Int) * (2217771351846455356121210121633857418137614958112447045773555748052830594924426040137531195259806749786068754129674268 : Int) * (625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 : Int) = (16169094051407065704072778022897281174188047968824560701334389640971103403432266349193159769430801743371158829245350940753035060 : Int) * 282168601739 * 2217277731201268210546992929216902945971091357855395104855876683900717975117432136478343360246292839113770199136208493 := rfl
  have hBridge21 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0) = N3.frac (16169094051407065704072778022897281174188047968824560701334389640971103403432266349193159769430801743371158829245350940753035060) (625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (16169094051407065704072778022897281174188047968824560701334389640971103403432266349193159769430801743371158829245350940753035060 : Int) * (625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 : Int) = (32338188102814131408145556045794562348376095937649121402668779281942206806864532698386319538861603486742317658490701881506070120 : Int) * 1 * 625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) = N3.frac (32338188102814131408145556045794562348376095937649121402668779281942206806864532698386319538861603486742317658490701881506070120) (625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71880802795905596126153846500651079866920929583772584773097821666437262559230970348656868909698667875156804358017174008726034751442245345678380933819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7290694795 : Int) * (22554178683991740968038775813788692063608081511524707070782108131425295515360796358561475364934450073197411640869140625 : Int) * (71880802795905596126153846500651079866920929583772584773097821666437262559230970348656868909698667875156804358017174008726034751442245345678380933819 : Int) = (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875 : Int) * 282168601739 * 254744157758536937788464455954742628916270265006023327640365564771705800791564273176131567638659552308541215760591362047576010054653720721 := rfl
  have hBridge31 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) = N3.frac (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875) (71880802795905596126153846500651079866920929583772584773097821666437262559230970348656868909698667875156804358017174008726034751442245345678380933819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (282168601739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7290694795 : Int) * (7290694795 : Int) * (79619119807342393824121 : Int) = (53154230593840092025 : Int) * 282168601739 * 282168601739 := rfl
  have hBridge36 : (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) = N3.frac (53154230593840092025) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G023082F00LogY ^ 2) = (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogY) := pow_two q11EdgeS001G023082F00LogY
  have hBridge38 : (q11EdgeS001G023082F00LogY ^ 2) = N3.frac (53154230593840092025) (79619119807342393824121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 79619119807342393824121 - (53154230593840092025 : Int) * 1) * (79619119807342393824121 : Int) = (79565965576748553732096 : Int) * 1 * 79619119807342393824121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2)) = N3.frac (79565965576748553732096) (79619119807342393824121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71880802795905596126153846500651079866920929583772584773097821666437262559230970348656868909698667875156804358017174008726034751442245345678380933819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (79619119807342393824121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71832814714948042457334287577981818562601524114178613778771047463195136322370375887069357028566398322108954319113637976361640128135478551817794617344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79565965576748553732096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875 : Int) * 79619119807342393824121 * (71832814714948042457334287577981818562601524114178613778771047463195136322370375887069357028566398322108954319113637976361640128135478551817794617344 : Int) = (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875 : Int) * 71880802795905596126153846500651079866920929583772584773097821666437262559230970348656868909698667875156804358017174008726034751442245345678380933819 * (79565965576748553732096 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))) = N3.frac (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875) (71832814714948042457334287577981818562601524114178613778771047463195136322370375887069357028566398322108954319113637976361640128135478551817794617344) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (71832814714948042457334287577981818562601524114178613778771047463195136322370375887069357028566398322108954319113637976361640128135478551817794617344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35916407357474021228667143788990909281300762057089306889385523731597568161185187943534678514283199161054477159556818988180820064067739275908897308672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875 : Int) * (35916407357474021228667143788990909281300762057089306889385523731597568161185187943534678514283199161054477159556818988180820064067739275908897308672 : Int) = (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875 : Int) * 1 * 71832814714948042457334287577981818562601524114178613778771047463195136322370375887069357028566398322108954319113637976361640128135478551817794617344 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2)))) = N3.frac (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875) (35916407357474021228667143788990909281300762057089306889385523731597568161185187943534678514283199161054477159556818988180820064067739275908897308672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G023082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G023082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G023082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G023082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1157837186137 : Int) * 137438953472 - (144729648267 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G023082F00LogUp - q11EdgeS001G023082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1157837186136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (144729648267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1157837186136 : Int) = (1 : Int) * 1099511627776 * (144729648267 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G023082F00LogUp - q11EdgeS001G023082F00LogDown) / q11EdgeS001G023082F00LogDown) = N3.frac (1) (1157837186136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35916407357474021228667143788990909281300762057089306889385523731597568161185187943534678514283199161054477159556818988180820064067739275908897308672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((32338188102814131408145556045794562348376095937649121402668779281942206806864532698386319538861603486742317658490701881506070120 : Int) * 35916407357474021228667143788990909281300762057089306889385523731597568161185187943534678514283199161054477159556818988180820064067739275908897308672 - (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875 : Int) * 625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327) * (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 : Int) = (428836526900488133252087652439188517448833365808191738513292507731365062511111897534396719528275701781322733773680904319805236688517335307683475433795 : Int) * 625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 * 35916407357474021228667143788990909281300762057089306889385523731597568161185187943534678514283199161054477159556818988180820064067739275908897308672 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))))) = N3.frac (428836526900488133252087652439188517448833365808191738513292507731365062511111897534396719528275701781322733773680904319805236688517335307683475433795) (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G023082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((428836526900488133252087652439188517448833365808191738513292507731365062511111897534396719528275701781322733773680904319805236688517335307683475433795 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232) * (3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 : Int) = (8431109704210126150349244147581780779720957894403704030240222581195324381241657973299911870610004380461727827470481679232852282750673966363736548280651391020184405791 : Int) * 8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))))) + ((q11EdgeS001G023082F00LogK : Rat) * L2.lo)) = N3.frac (8431109704210126150349244147581780779720957894403704030240222581195324381241657973299911870610004380461727827470481679232852282750673966363736548280651391020184405791) (3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35916407357474021228667143788990909281300762057089306889385523731597568161185187943534678514283199161054477159556818988180820064067739275908897308672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((32338188102814131408145556045794562348376095937649121402668779281942206806864532698386319538861603486742317658490701881506070120 : Int) * 35916407357474021228667143788990909281300762057089306889385523731597568161185187943534678514283199161054477159556818988180820064067739275908897308672 + (164435633136878535698668564183761106458005248796008914354850812332909577945177800558419102130648320664847738057557052830810546875 : Int) * 625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327) * (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 : Int) = (428836526900488133328056914948426400941618242461089369696890932675121180943052972832200944538947845639312358958040428466964891671108693715517948090045 : Int) * 625646157080084143753555647188253304508732711961883710494568013013277683337069220274317561615831209071061025030831536075786369327 * 35916407357474021228667143788990909281300762057089306889385523731597568161185187943534678514283199161054477159556818988180820064067739275908897308672 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))))) = N3.frac (428836526900488133328056914948426400941618242461089369696890932675121180943052972832200944538947845639312358958040428466964891671108693715517948090045) (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1157837186136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((428836526900488133328056914948426400941618242461089369696890932675121180943052972832200944538947845639312358958040428466964891671108693715517948090045 : Int) * 1157837186136 + (1 : Int) * 8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232) * (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 : Int) = (428836526907653812750795688949358892110657341923033199948308742102132651880492253002065895060458283174934918848217350180371981908791218072163394836157 : Int) * 8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 * 1157837186136 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))))) + ((q11EdgeS001G023082F00LogUp - q11EdgeS001G023082F00LogDown) / q11EdgeS001G023082F00LogDown)) = N3.frac (428836526907653812750795688949358892110657341923033199948308742102132651880492253002065895060458283174934918848217350180371981908791218072163394836157) (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G023082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((428836526907653812750795688949358892110657341923033199948308742102132651880492253002065895060458283174934918848217350180371981908791218072163394836157 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232) * (3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 : Int) = (8431109704213543012609870991419947908938720987761082113262796844995149324328150761335145506640146171156194283542781017992836059745306095233408001616776260995372120289 : Int) * 8296690099576498903822110215256900043980476035187629891448055981999038245233778414956510736799419006203584223857625186269769434799647772734955278303232 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))))) + ((q11EdgeS001G023082F00LogUp - q11EdgeS001G023082F00LogDown) / q11EdgeS001G023082F00LogDown)) + ((q11EdgeS001G023082F00LogK : Rat) * L2.hi)) = N3.frac (8431109704213543012609870991419947908938720987761082113262796844995149324328150761335145506640146171156194283542781017992836059745306095233408001616776260995372120289) (3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343201341503 : Int) * 3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 ≤ (8431109704210126150349244147581780779720957894403704030240222581195324381241657973299911870610004380461727827470481679232852282750673966363736548280651391020184405791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2071151552735705928803132995381624230459746152458659578296577845098901022269272154111028224078253441673347463183553987577741054011700690111627778201625282953730850816 rfl
  have hInt114 : (8431109704210126150349244147581780779720957894403704030240222581195324381241657973299911870610004380461727827470481679232852282750673966363736548280651391020184405791 : Int) * 1099511627776 < ((2343201341503 : Int)+1) * 3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1885018576838353988561993717063110363876036869080852050544848995682805904664864434441690289791708776708335993169454848343436540554476569684016637798374717046269149183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))))) + ((q11EdgeS001G023082F00LogK : Rat) * L2.lo))) = N3.frac (2343201341503) 1099511627776 := root129_rdn_cert (2343201341503 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343201341505 : Int)-1) * 3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 < (8431109704213543012609870991419947908938720987761082113262796844995149324328150761335145506640146171156194283542781017992836059745306095233408001616776260995372120289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871861209229850234062502045496517987031792094536246893845505201193437026839407557526632596764593815175509509948757166377116687246186046238264812616617981806865547263 rfl
  have hInt118 : (8431109704213543012609870991419947908938720987761082113262796844995149324328150761335145506640146171156194283542781017992836059745306095233408001616776260995372120289 : Int) * 1099511627776 ≤ (2343201341505 : Int) * 3956170129574059917365126712444734594335783021539511628841426840781706926934136588552718513869962218381683456353008835921177594566177259795644416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2084308920344209683302624666948216607303990927003264734995921639588269900094729031026085917105368403206173946404251669544060907319991213557379603383382018193134452736 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))))) + ((q11EdgeS001G023082F00LogUp - q11EdgeS001G023082F00LogDown) / q11EdgeS001G023082F00LogDown)) + ((q11EdgeS001G023082F00LogK : Rat) * L2.hi))) = N3.frac (2343201341505) 1099511627776 := root129_rup_cert (2343201341505 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G023082F00LogPositive.lo = N3.frac (2343201341503) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G023082F00LogPositive.hi = N3.frac (2343201341505) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343201341503 : Int) * 1099511627776 = (2343201341503 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))))) + ((q11EdgeS001G023082F00LogK : Rat) * L2.lo))) = q11EdgeS001G023082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343201341505 : Int) * 1099511627776 = (2343201341505 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F00LogY * q11EdgeS001G023082F00LogP6) / ((1 : Rat) - (q11EdgeS001G023082F00LogY ^ 2))))) + ((q11EdgeS001G023082F00LogUp - q11EdgeS001G023082F00LogDown) / q11EdgeS001G023082F00LogDown)) + ((q11EdgeS001G023082F00LogK : Rat) * L2.hi))) = q11EdgeS001G023082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G023082F00LogValue : QI := ⟨((2343201341503 : Rat) / 1099511627776), ((2343201341505 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082F00LogValue_exact : logI q11EdgeS001G023082F00LogArgument = q11EdgeS001G023082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082F00LogArgument q11EdgeS001G023082F00LogK q11EdgeS001G023082F00LogPositive q11EdgeS001G023082F00LogValue q11EdgeS001G023082F00LogK_exact q11EdgeS001G023082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F00LogArgument = N3.frac (826606593891138127596156836171198402675161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (826606593891138127596156836171198402675161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826606593891138127596156836171198402675160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082F00LogPositive.lo = N3.frac (2343201341503) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082F00LogPositive.hi = N3.frac (2343201341505) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G023082F00LogValue.lo = N3.frac (2343201341503) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082F00LogValue.hi = N3.frac (2343201341505) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343201341503 : Int) * 1099511627776 = (2343201341503 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082F00LogPositive.lo = q11EdgeS001G023082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2343201341505 : Int) * 1099511627776 = (2343201341505 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G023082F00LogPositive.hi = q11EdgeS001G023082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082F00AtanMagnitude : Rat := ((908509707377659840869 : Rat) / 34881305762500000000)
def q11EdgeS001G023082F00AtanReduced : Rat := ((34881305762500000000 : Rat) / 908509707377659840869)
def q11EdgeS001G023082F00AtanRatio : Rat := ((34881305762500000000 : Rat) / 908509707377659840869)
def q11EdgeS001G023082F00AtanDown : Rat := ((21107315071 : Rat) / 549755813888)
def q11EdgeS001G023082F00AtanUp : Rat := ((42214630143 : Rat) / 1099511627776)
def q11EdgeS001G023082F00AtanIndex : Nat := 0
theorem q11EdgeS001G023082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082F00AtanArgument = q11EdgeS001G023082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082F00AtanArgument = N3.frac (908509707377659840869) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (908509707377659840869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908509707377659840869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082F00AtanMagnitude = N3.frac (908509707377659840869) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908509707377659840869 : Int) * 34881305762500000000 = (908509707377659840869 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082F00AtanArgument = q11EdgeS001G023082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082F00AtanMagnitude = q11EdgeS001G023082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G023082F00AtanMagnitude = N3.frac (908509707377659840869) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (908509707377659840869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873628401615159840868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (908509707377659840869 : Int) = (34881305762500000000 : Int) * 1 * (908509707377659840869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082F00AtanMagnitude) = N3.frac (34881305762500000000) (908509707377659840869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082F00AtanReduced = N3.frac (34881305762500000000) (908509707377659840869) := rfl
  have hInt14 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 908509707377659840869 = (34881305762500000000 : Int) * 908509707377659840869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082F00AtanMagnitude) = q11EdgeS001G023082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082F00AtanIndex_exact : atIdx q11EdgeS001G023082F00AtanReduced = q11EdgeS001G023082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G023082F00AtanReduced = N3.frac (34881305762500000000) (908509707377659840869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908509707377659840869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908509707377659840868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 908509707377659840869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629459261277659840868 rfl
  have hBridge13 : q11EdgeS001G023082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082F00AtanIndex]
theorem q11EdgeS001G023082F00AtanRatio_exact : (q11EdgeS001G023082F00AtanReduced - (q11EdgeS001G023082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082F00AtanReduced * ((q11EdgeS001G023082F00AtanIndex : Rat) / 4)) = q11EdgeS001G023082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G023082F00AtanReduced = N3.frac (34881305762500000000) (908509707377659840869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 908509707377659840869) * (908509707377659840869 : Int) = (34881305762500000000 : Int) * 908509707377659840869 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082F00AtanReduced - ((q11EdgeS001G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (908509707377659840869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908509707377659840869 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082F00AtanReduced * ((q11EdgeS001G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082F00AtanReduced * ((q11EdgeS001G023082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (908509707377659840869 : Int) = (34881305762500000000 : Int) * 908509707377659840869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082F00AtanReduced - ((q11EdgeS001G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082F00AtanReduced * ((q11EdgeS001G023082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (908509707377659840869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082F00AtanRatio = N3.frac (34881305762500000000) (908509707377659840869) := rfl
  have hInt35 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908509707377659840869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 908509707377659840869 = (34881305762500000000 : Int) * 908509707377659840869 := rfl
  have hBridge38 : ((q11EdgeS001G023082F00AtanReduced - ((q11EdgeS001G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082F00AtanReduced * ((q11EdgeS001G023082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082F00AtanDown_exact : rdn q11EdgeS001G023082F00AtanRatio = q11EdgeS001G023082F00AtanDown := by
  have hBridge1 : q11EdgeS001G023082F00AtanRatio = N3.frac (34881305762500000000) (908509707377659840869) := rfl
  have hInt2 : 0 < (908509707377659840869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42214630142 : Int) * 908509707377659840869 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514184963428589126602 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((42214630142 : Int)+1) * 908509707377659840869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394324743949070714266 rfl
  have hBridge5 : (rdn q11EdgeS001G023082F00AtanRatio) = N3.frac (42214630142) 1099511627776 := root129_rdn_cert (42214630142 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42214630142 : Int) * 549755813888 = (21107315071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082F00AtanRatio) = q11EdgeS001G023082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082F00AtanUp_exact : rup q11EdgeS001G023082F00AtanRatio = q11EdgeS001G023082F00AtanUp := by
  have hBridge1 : q11EdgeS001G023082F00AtanRatio = N3.frac (34881305762500000000) (908509707377659840869) := rfl
  have hInt2 : 0 < (908509707377659840869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42214630143 : Int)-1) * 908509707377659840869 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514184963428589126601 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (42214630143 : Int) * 908509707377659840869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394324743949070714267 rfl
  have hBridge5 : (rup q11EdgeS001G023082F00AtanRatio) = N3.frac (42214630143) 1099511627776 := root129_rup_cert (42214630143 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082F00AtanUp = N3.frac (42214630143) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42214630143 : Int) * 1099511627776 = (42214630143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082F00AtanRatio) = q11EdgeS001G023082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082F00AtanH0 : Rat := ((8733499235446877430489686266745071774370055904550977875848783844210577096214116144402154077196908295999609988751600751557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G023082F00AtanH1 : Rat := ((9628458219355016892572814998144883254749655907693729408028984635771237498437527858061613756628283 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G023082F00AtanH2 : Rat := ((19111519718774734604421701268102576189080046282719583822606273731442110917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G023082F00AtanH3 : Rat := ((9032685852614734862979107016596864090478624196159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G023082F00AtanH4 : Rat := ((3320536335194672056826615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G023082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082F00AtanP1 : Rat := ((445518749506463735041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G023082F00AtanP2 : Rat := ((198486956161803180555173082329680251271681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G023082F00AtanP3 : Rat := ((88429660502550839759787905479479414367479436037379949290673921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G023082F00AtanP4 : Rat := ((39397071766377577585209659567281183707367478807423985945916188260242721617672565761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G023082F00AtanP5 : Rat := ((17552134147572946743890963739610039920062849379480554997561526134412427898488982305182594237673752531201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G023082F00AtanP6 : Rat := ((7819804856596400037902398850593023477838458431659746900536040242430859900622163222285925979812753706950465769711386349514241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G023082F00AtanH6_exact : hsum (-q11EdgeS001G023082F00AtanDown ^ 2) 6 0 = q11EdgeS001G023082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge8 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (-445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082F00AtanH5_exact : hsum (-q11EdgeS001G023082F00AtanDown ^ 2) 5 1 = q11EdgeS001G023082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge8 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (-445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-445518749506463735041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH6)) = q11EdgeS001G023082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F00AtanDown ^ 2) 5 0 q11EdgeS001G023082F00AtanH6 q11EdgeS001G023082F00AtanH5 q11EdgeS001G023082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_869bead6f9a01dbd : q11EdgeS001G023082F00AtanH4 = N3.frac (3320536335194672056826615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanH4_exact : hsum (-q11EdgeS001G023082F00AtanDown ^ 2) 4 2 = q11EdgeS001G023082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge8 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (-445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F00AtanH4 = N3.frac (3320536335194672056826615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_869bead6f9a01dbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-445518749506463735041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-445518749506463735041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH5) = N3.frac (-445518749506463735041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-445518749506463735041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320536335194672056826615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH5)) = N3.frac (3320536335194672056826615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320536335194672056826615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320536335194672056826615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH5)) = q11EdgeS001G023082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F00AtanDown ^ 2) 4 1 q11EdgeS001G023082F00AtanH5 q11EdgeS001G023082F00AtanH4 q11EdgeS001G023082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_10246e4a2b7ec7f2 : q11EdgeS001G023082F00AtanH3 = N3.frac (9032685852614734862979107016596864090478624196159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanH3_exact : hsum (-q11EdgeS001G023082F00AtanDown ^ 2) 3 3 = q11EdgeS001G023082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge8 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (-445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F00AtanH3 = N3.frac (9032685852614734862979107016596864090478624196159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10246e4a2b7ec7f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F00AtanH4 = N3.frac (3320536335194672056826615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_869bead6f9a01dbd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-445518749506463735041 : Int) * (3320536335194672056826615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1479361195746706200884697976448156234636916215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH4) = N3.frac (-1479361195746706200884697976448156234636916215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1479361195746706200884697976448156234636916215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032685852614734862979107016596864090478624196159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH4)) = N3.frac (9032685852614734862979107016596864090478624196159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032685852614734862979107016596864090478624196159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032685852614734862979107016596864090478624196159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH4)) = q11EdgeS001G023082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F00AtanDown ^ 2) 3 2 q11EdgeS001G023082F00AtanH4 q11EdgeS001G023082F00AtanH3 q11EdgeS001G023082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb1400c736ff8d8f : q11EdgeS001G023082F00AtanH2 = N3.frac (19111519718774734604421701268102576189080046282719583822606273731442110917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanH2_exact : hsum (-q11EdgeS001G023082F00AtanDown ^ 2) 2 4 = q11EdgeS001G023082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge8 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (-445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F00AtanH2 = N3.frac (19111519718774734604421701268102576189080046282719583822606273731442110917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb1400c736ff8d8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F00AtanH3 = N3.frac (9032685852614734862979107016596864090478624196159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10246e4a2b7ec7f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-445518749506463735041 : Int) * (9032685852614734862979107016596864090478624196159 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4024230905741642869488396425867673022885557627345541660848683385907519 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH3) = N3.frac (-4024230905741642869488396425867673022885557627345541660848683385907519) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4024230905741642869488396425867673022885557627345541660848683385907519 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19111519718774734604421701268102576189080046282719583822606273731442110917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH3)) = N3.frac (19111519718774734604421701268102576189080046282719583822606273731442110917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19111519718774734604421701268102576189080046282719583822606273731442110917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19111519718774734604421701268102576189080046282719583822606273731442110917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH3)) = q11EdgeS001G023082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F00AtanDown ^ 2) 2 3 q11EdgeS001G023082F00AtanH3 q11EdgeS001G023082F00AtanH2 q11EdgeS001G023082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f3baca3a92747378 : q11EdgeS001G023082F00AtanH1 = N3.frac (9628458219355016892572814998144883254749655907693729408028984635771237498437527858061613756628283) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanH1_exact : hsum (-q11EdgeS001G023082F00AtanDown ^ 2) 1 5 = q11EdgeS001G023082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge8 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (-445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F00AtanH1 = N3.frac (9628458219355016892572814998144883254749655907693729408028984635771237498437527858061613756628283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3baca3a92747378
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F00AtanH2 = N3.frac (19111519718774734604421701268102576189080046282719583822606273731442110917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb1400c736ff8d8f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-445518749506463735041 : Int) * (19111519718774734604421701268102576189080046282719583822606273731442110917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8514540366276643232849340237275699805514886532575081380519493270417904986846498487297221542597 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH2) = N3.frac (-8514540366276643232849340237275699805514886532575081380519493270417904986846498487297221542597) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8514540366276643232849340237275699805514886532575081380519493270417904986846498487297221542597 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628458219355016892572814998144883254749655907693729408028984635771237498437527858061613756628283 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH2)) = N3.frac (9628458219355016892572814998144883254749655907693729408028984635771237498437527858061613756628283) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628458219355016892572814998144883254749655907693729408028984635771237498437527858061613756628283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628458219355016892572814998144883254749655907693729408028984635771237498437527858061613756628283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH2)) = q11EdgeS001G023082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F00AtanDown ^ 2) 1 4 q11EdgeS001G023082F00AtanH2 q11EdgeS001G023082F00AtanH1 q11EdgeS001G023082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85535d451628b864 : q11EdgeS001G023082F00AtanH0 = N3.frac (8733499235446877430489686266745071774370055904550977875848783844210577096214116144402154077196908295999609988751600751557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanH0_exact : hsum (-q11EdgeS001G023082F00AtanDown ^ 2) 0 6 = q11EdgeS001G023082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge8 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (-445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F00AtanH0 = N3.frac (8733499235446877430489686266745071774370055904550977875848783844210577096214116144402154077196908295999609988751600751557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_85535d451628b864
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F00AtanH1 = N3.frac (9628458219355016892572814998144883254749655907693729408028984635771237498437527858061613756628283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3baca3a92747378
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-445518749506463735041 : Int) * (9628458219355016892572814998144883254749655907693729408028984635771237498437527858061613756628283 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4289658665562279625313665862776023044427076067439577235429701114954163833105280785073607486370596505667834378838764603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH1) = N3.frac (-4289658665562279625313665862776023044427076067439577235429701114954163833105280785073607486370596505667834378838764603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4289658665562279625313665862776023044427076067439577235429701114954163833105280785073607486370596505667834378838764603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733499235446877430489686266745071774370055904550977875848783844210577096214116144402154077196908295999609988751600751557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH1)) = N3.frac (8733499235446877430489686266745071774370055904550977875848783844210577096214116144402154077196908295999609988751600751557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733499235446877430489686266745071774370055904550977875848783844210577096214116144402154077196908295999609988751600751557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733499235446877430489686266745071774370055904550977875848783844210577096214116144402154077196908295999609988751600751557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082F00AtanDown ^ 2)) * q11EdgeS001G023082F00AtanH1)) = q11EdgeS001G023082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F00AtanDown ^ 2) 0 5 q11EdgeS001G023082F00AtanH1 q11EdgeS001G023082F00AtanH0 q11EdgeS001G023082F00AtanH1_exact hBridge33
theorem q11EdgeS001G023082F00AtanP0_exact : (q11EdgeS001G023082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e150b9c862c748a : q11EdgeS001G023082F00AtanP1 = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanP1_exact : (q11EdgeS001G023082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G023082F00AtanP1 = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e150b9c862c748a
  have hBridge2 : q11EdgeS001G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge10 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (445518749506463735041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F00AtanP0 * (q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (445518749506463735041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (445518749506463735041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F00AtanP0 * (q11EdgeS001G023082F00AtanDown ^ 2)) = q11EdgeS001G023082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00AtanDown ^ 2) 0 q11EdgeS001G023082F00AtanP0 q11EdgeS001G023082F00AtanP1 q11EdgeS001G023082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_90211a1e85d6b633 : q11EdgeS001G023082F00AtanP2 = N3.frac (198486956161803180555173082329680251271681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanP2_exact : (q11EdgeS001G023082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G023082F00AtanP2 = N3.frac (198486956161803180555173082329680251271681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90211a1e85d6b633
  have hBridge2 : q11EdgeS001G023082F00AtanP1 = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e150b9c862c748a
  have hBridge3 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge10 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (445518749506463735041 : Int) * (445518749506463735041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (198486956161803180555173082329680251271681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F00AtanP1 * (q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (198486956161803180555173082329680251271681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198486956161803180555173082329680251271681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (198486956161803180555173082329680251271681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F00AtanP1 * (q11EdgeS001G023082F00AtanDown ^ 2)) = q11EdgeS001G023082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00AtanDown ^ 2) 1 q11EdgeS001G023082F00AtanP1 q11EdgeS001G023082F00AtanP2 q11EdgeS001G023082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bde191bb26199bbd : q11EdgeS001G023082F00AtanP3 = N3.frac (88429660502550839759787905479479414367479436037379949290673921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanP3_exact : (q11EdgeS001G023082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G023082F00AtanP3 = N3.frac (88429660502550839759787905479479414367479436037379949290673921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bde191bb26199bbd
  have hBridge2 : q11EdgeS001G023082F00AtanP2 = N3.frac (198486956161803180555173082329680251271681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90211a1e85d6b633
  have hBridge3 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge10 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198486956161803180555173082329680251271681 : Int) * (445518749506463735041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (88429660502550839759787905479479414367479436037379949290673921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F00AtanP2 * (q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (88429660502550839759787905479479414367479436037379949290673921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88429660502550839759787905479479414367479436037379949290673921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (88429660502550839759787905479479414367479436037379949290673921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F00AtanP2 * (q11EdgeS001G023082F00AtanDown ^ 2)) = q11EdgeS001G023082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00AtanDown ^ 2) 2 q11EdgeS001G023082F00AtanP2 q11EdgeS001G023082F00AtanP3 q11EdgeS001G023082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8a5b0bb6b8f2ae39 : q11EdgeS001G023082F00AtanP4 = N3.frac (39397071766377577585209659567281183707367478807423985945916188260242721617672565761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanP4_exact : (q11EdgeS001G023082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G023082F00AtanP4 = N3.frac (39397071766377577585209659567281183707367478807423985945916188260242721617672565761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8a5b0bb6b8f2ae39
  have hBridge2 : q11EdgeS001G023082F00AtanP3 = N3.frac (88429660502550839759787905479479414367479436037379949290673921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bde191bb26199bbd
  have hBridge3 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge10 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88429660502550839759787905479479414367479436037379949290673921 : Int) * (445518749506463735041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (39397071766377577585209659567281183707367478807423985945916188260242721617672565761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F00AtanP3 * (q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (39397071766377577585209659567281183707367478807423985945916188260242721617672565761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39397071766377577585209659567281183707367478807423985945916188260242721617672565761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (39397071766377577585209659567281183707367478807423985945916188260242721617672565761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F00AtanP3 * (q11EdgeS001G023082F00AtanDown ^ 2)) = q11EdgeS001G023082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00AtanDown ^ 2) 3 q11EdgeS001G023082F00AtanP3 q11EdgeS001G023082F00AtanP4 q11EdgeS001G023082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8610483338a9c2f4 : q11EdgeS001G023082F00AtanP5 = N3.frac (17552134147572946743890963739610039920062849379480554997561526134412427898488982305182594237673752531201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanP5_exact : (q11EdgeS001G023082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G023082F00AtanP5 = N3.frac (17552134147572946743890963739610039920062849379480554997561526134412427898488982305182594237673752531201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8610483338a9c2f4
  have hBridge2 : q11EdgeS001G023082F00AtanP4 = N3.frac (39397071766377577585209659567281183707367478807423985945916188260242721617672565761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8a5b0bb6b8f2ae39
  have hBridge3 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge10 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39397071766377577585209659567281183707367478807423985945916188260242721617672565761 : Int) * (445518749506463735041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (17552134147572946743890963739610039920062849379480554997561526134412427898488982305182594237673752531201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F00AtanP4 * (q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (17552134147572946743890963739610039920062849379480554997561526134412427898488982305182594237673752531201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17552134147572946743890963739610039920062849379480554997561526134412427898488982305182594237673752531201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (17552134147572946743890963739610039920062849379480554997561526134412427898488982305182594237673752531201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F00AtanP4 * (q11EdgeS001G023082F00AtanDown ^ 2)) = q11EdgeS001G023082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00AtanDown ^ 2) 4 q11EdgeS001G023082F00AtanP4 q11EdgeS001G023082F00AtanP5 q11EdgeS001G023082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b475c853173b4e2c : q11EdgeS001G023082F00AtanP6 = N3.frac (7819804856596400037902398850593023477838458431659746900536040242430859900622163222285925979812753706950465769711386349514241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanP6_exact : (q11EdgeS001G023082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G023082F00AtanP6 = N3.frac (7819804856596400037902398850593023477838458431659746900536040242430859900622163222285925979812753706950465769711386349514241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b475c853173b4e2c
  have hBridge2 : q11EdgeS001G023082F00AtanP5 = N3.frac (17552134147572946743890963739610039920062849379480554997561526134412427898488982305182594237673752531201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8610483338a9c2f4
  have hBridge3 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21107315071 : Int) * (21107315071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (445518749506463735041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F00AtanDown ^ 2) = (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanDown) := pow_two q11EdgeS001G023082F00AtanDown
  have hBridge10 : (q11EdgeS001G023082F00AtanDown ^ 2) = N3.frac (445518749506463735041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17552134147572946743890963739610039920062849379480554997561526134412427898488982305182594237673752531201 : Int) * (445518749506463735041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7819804856596400037902398850593023477838458431659746900536040242430859900622163222285925979812753706950465769711386349514241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F00AtanP5 * (q11EdgeS001G023082F00AtanDown ^ 2)) = N3.frac (7819804856596400037902398850593023477838458431659746900536040242430859900622163222285925979812753706950465769711386349514241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7819804856596400037902398850593023477838458431659746900536040242430859900622163222285925979812753706950465769711386349514241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7819804856596400037902398850593023477838458431659746900536040242430859900622163222285925979812753706950465769711386349514241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F00AtanP5 * (q11EdgeS001G023082F00AtanDown ^ 2)) = q11EdgeS001G023082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F00AtanDown ^ 2) 5 q11EdgeS001G023082F00AtanP5 q11EdgeS001G023082F00AtanP6 q11EdgeS001G023082F00AtanP5_exact hBridge19
def q11EdgeS001G023082F00AtanSeries : QI := ⟨((724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Rat) / (45045 * 2 ^ 507)), ((724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G023082F00AtanShifted : QI := ⟨((724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Rat) / (45045 * 2 ^ 507)), ((724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G023082F00AtanPositive : QI := ⟨((551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G023082F00AtanValue : QI := ⟨((1684914920541 : Rat) / 1099511627776), ((1684914920543 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_36f344dd5cfba397 : q11EdgeS001G023082F00AtanSeries.lo = N3.frac (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c166ae45e105118 : q11EdgeS001G023082F00AtanSeries.hi = N3.frac (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanSeries_exact : atser q11EdgeS001G023082F00AtanRatio = q11EdgeS001G023082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082F00AtanRatio q11EdgeS001G023082F00AtanDown q11EdgeS001G023082F00AtanUp q11EdgeS001G023082F00AtanH0 q11EdgeS001G023082F00AtanP6 q11EdgeS001G023082F00AtanSeries
    q11EdgeS001G023082F00AtanDown_exact q11EdgeS001G023082F00AtanUp_exact q11EdgeS001G023082F00AtanH0_exact q11EdgeS001G023082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F00AtanDown = N3.frac (21107315071) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G023082F00AtanUp = N3.frac (42214630143) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082F00AtanH0 = N3.frac (8733499235446877430489686266745071774370055904550977875848783844210577096214116144402154077196908295999609988751600751557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_85535d451628b864
  have hBridge7 : q11EdgeS001G023082F00AtanP6 = N3.frac (7819804856596400037902398850593023477838458431659746900536040242430859900622163222285925979812753706950465769711386349514241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b475c853173b4e2c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21107315071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21107315071 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21107315071 : Int) * (8733499235446877430489686266745071774370055904550977875848783844210577096214116144402154077196908295999609988751600751557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (184340720034914853408464709848129979578137792525241392806690602151927230040527630737683999038482399910757496925698803018713992815547 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanH0) = N3.frac (184340720034914853408464709848129979578137792525241392806690602151927230040527630737683999038482399910757496925698803018713992815547) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21107315071 : Int) * (7819804856596400037902398850593023477838458431659746900536040242430859900622163222285925979812753706950465769711386349514241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (165055084901916188284362274486175201741236528157978799297729900187723382855891748058377648504892178076726683591498760415405612588426111 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanP6) = N3.frac (165055084901916188284362274486175201741236528157978799297729900187723382855891748058377648504892178076726683591498760415405612588426111) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (165055084901916188284362274486175201741236528157978799297729900187723382855891748058377648504892178076726683591498760415405612588426111 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (165055084901916188284362274486175201741236528157978799297729900187723382855891748058377648504892178076726683591498760415405612588426111 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanP6) / (13 : Rat)) = N3.frac (165055084901916188284362274486175201741236528157978799297729900187723382855891748058377648504892178076726683591498760415405612588426111) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((184340720034914853408464709848129979578137792525241392806690602151927230040527630737683999038482399910757496925698803018713992815547 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (165055084901916188284362274486175201741236528157978799297729900187723382855891748058377648504892178076726683591498760415405612588426111 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanH0) - ((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanP6) / (13 : Rat))) = N3.frac (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((184340720034914853408464709848129979578137792525241392806690602151927230040527630737683999038482399910757496925698803018713992815547 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (165055084901916188284362274486175201741236528157978799297729900187723382855891748058377648504892178076726683591498760415405612588426111 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (724276332183821080780574946485813558653879925032740436284620747800786973746151874353694935741373630756197556154624400882361901110098130858123816184638058999 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanH0) + ((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanP6) / (13 : Rat))) = N3.frac (724276332183821080780574946485813558653879925032740436284620747800786973746151874353694935741373630756197556154624400882361901110098130858123816184638058999) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42214630143 : Int) * 549755813888 - (21107315071 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G023082F00AtanUp - q11EdgeS001G023082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((724276332183821080780574946485813558653879925032740436284620747800786973746151874353694935741373630756197556154624400882361901110098130858123816184638058999 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanH0) + ((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G023082F00AtanUp - q11EdgeS001G023082F00AtanDown)) = N3.frac (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082F00AtanSeries.lo = N3.frac (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36f344dd5cfba397
  have hBridge52 : q11EdgeS001G023082F00AtanSeries.hi = N3.frac (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c166ae45e105118
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanH0) - ((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanP6) / (13 : Rat))) = q11EdgeS001G023082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanH0) + ((q11EdgeS001G023082F00AtanDown * q11EdgeS001G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G023082F00AtanUp - q11EdgeS001G023082F00AtanDown)) = q11EdgeS001G023082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_99a70e2c806b200a : q11EdgeS001G023082F00AtanShifted.lo = N3.frac (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85ffd40d6d3a1e2c : q11EdgeS001G023082F00AtanShifted.hi = N3.frac (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanShifted_exact : atanS q11EdgeS001G023082F00AtanReduced = q11EdgeS001G023082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082F00AtanReduced q11EdgeS001G023082F00AtanRatio q11EdgeS001G023082F00AtanIndex q11EdgeS001G023082F00AtanSeries q11EdgeS001G023082F00AtanShifted
    q11EdgeS001G023082F00AtanIndex_exact q11EdgeS001G023082F00AtanRatio_exact q11EdgeS001G023082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F00AtanSeries.lo = N3.frac (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36f344dd5cfba397
  have hBridge5 : q11EdgeS001G023082F00AtanSeries.hi = N3.frac (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c166ae45e105118
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082F00AtanSeries.lo) = N3.frac (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082F00AtanSeries.hi) = N3.frac (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082F00AtanShifted.lo = N3.frac (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99a70e2c806b200a
  have hBridge17 : q11EdgeS001G023082F00AtanShifted.hi = N3.frac (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85ffd40d6d3a1e2c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082F00AtanSeries.lo) = q11EdgeS001G023082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082F00AtanSeries.hi) = q11EdgeS001G023082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d3caa0bd7529d81e : q11EdgeS001G023082F00AtanPositive.lo = N3.frac (551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0280df3c8e4c123 : q11EdgeS001G023082F00AtanPositive.hi = N3.frac (551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F00AtanPositive_exact : atanP q11EdgeS001G023082F00AtanMagnitude = q11EdgeS001G023082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082F00AtanMagnitude q11EdgeS001G023082F00AtanReduced q11EdgeS001G023082F00AtanShifted q11EdgeS001G023082F00AtanPositive
    q11EdgeS001G023082F00AtanReduced_exact q11EdgeS001G023082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F00AtanMagnitude = N3.frac (908509707377659840869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (908509707377659840869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873628401615159840868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082F00AtanShifted.lo = N3.frac (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99a70e2c806b200a
  have hBridge24 : q11EdgeS001G023082F00AtanShifted.hi = N3.frac (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85ffd40d6d3a1e2c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (724276332200986506006280985311812587855055849867023346848139256771789259542822390708081696283160641060457199201608581071859430569122234137478496459494240759 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082F00AtanShifted.hi) = N3.frac (551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (724276332183821079636743208115534373843249362843546288217851607665993894612883666052771892550043816711640452015721606810645983821011721179362920946845109769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082F00AtanShifted.lo) = N3.frac (551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082F00AtanPositive.lo = N3.frac (551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3caa0bd7529d81e
  have hBridge46 : q11EdgeS001G023082F00AtanPositive.hi = N3.frac (551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0280df3c8e4c123
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082F00AtanShifted.hi) = q11EdgeS001G023082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082F00AtanShifted.lo) = q11EdgeS001G023082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082F00AtanValue_exact : atanI q11EdgeS001G023082F00AtanArgument = q11EdgeS001G023082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082F00AtanArgument q11EdgeS001G023082F00AtanMagnitude q11EdgeS001G023082F00AtanPositive q11EdgeS001G023082F00AtanValue
    q11EdgeS001G023082F00AtanMagnitude_exact q11EdgeS001G023082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F00AtanArgument = N3.frac (908509707377659840869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (908509707377659840869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908509707377659840869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082F00AtanPositive.lo = N3.frac (551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3caa0bd7529d81e
  have hBridge10 : q11EdgeS001G023082F00AtanPositive.hi = N3.frac (551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0280df3c8e4c123
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684914920541 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 114969337703508673317837809314993162070934337389541723056316134553521269421728644729100734302593627547494433021341684343320491701846436900070607230823505742201263275114496 rfl
  have hInt13 : (551648732761925689017469765822523068180363047637287953324284021785147870975753702633494070373014357926225455056679599376167945198427864989921843179190309290784086175101221 : Int) * 1099511627776 < ((1684914920541 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 245015720725890034042377351558051769109726407151497958199237722077070397714620391708196388033393561805195241506309544657192670703205827577681305672651694257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G023082F00AtanPositive.lo) = N3.frac (1684914920541) 1099511627776 := root129_rdn_cert (1684914920541 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684914920543 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114969363670437639028648352667530427198439885274923044583645119321949246890384136732281224088612301825586567697508277108169147609979950273812509678192447210190240871350271 rfl
  have hInt17 : (551648732762253093544445506261998976626752107279228652883871706022108504656726653279854079103385983943922514001830585094454172020088614744507607071519699851110772985712347 : Int) * 1099511627776 ≤ (1684914920543 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 245015694758961068331566808205514503982220859266116636671908737308642420245964899705015898247374887527103106830142951892344014795072314203939403225282752789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G023082F00AtanPositive.hi) = N3.frac (1684914920543) 1099511627776 := root129_rup_cert (1684914920543 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082F00AtanValue.lo = N3.frac (1684914920541) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G023082F00AtanValue.hi = N3.frac (1684914920543) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684914920541 : Int) * 1099511627776 = (1684914920541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082F00AtanPositive.lo) = q11EdgeS001G023082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684914920543 : Int) * 1099511627776 = (1684914920543 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082F00AtanPositive.hi) = q11EdgeS001G023082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082F00 : EV := ⟨⟨((49588437693 : Rat) / 137438953472), ((99176875387 : Rat) / 274877906944)⟩, ⟨((2343201341503 : Rat) / 2199023255552), ((2343201341505 : Rat) / 2199023255552)⟩, ⟨((1684914920541 : Rat) / 1099511627776), ((1684914920543 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G023082F00AtU_exact : edge q11EdgeS001G023082F00U q11EdgeS001G023082Y = q11EdgeS001G023082F00 := by
  refine q11Edge082_exact q11EdgeS001G023082F00U q11EdgeS001G023082Y q11EdgeS001G023082F00LogArgument q11EdgeS001G023082F00AtanArgument q11EdgeS001G023082F00LogValue q11EdgeS001G023082F00AtanValue q11EdgeS001G023082F00
    q11EdgeS001G023082F00LogArgument_exact q11EdgeS001G023082F00AtanArgument_exact q11EdgeS001G023082F00LogValue_exact q11EdgeS001G023082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F00U = N3.frac (908509707377659840869) (313242445333504405000) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (313242445333504405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313242445333504404999 rfl
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (908509707377659840869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908509707377659840869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082F00LogValue.lo = N3.frac (2343201341503) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082F00LogValue.hi = N3.frac (2343201341505) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2343201341503 : Int) * (2199023255552 : Int) = (2343201341503 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.lo) = N3.frac (2343201341503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2343201341505 : Int) * (2199023255552 : Int) = (2343201341505 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.hi) = N3.frac (2343201341505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082F00AtanValue.lo = N3.frac (1684914920541) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G023082F00AtanValue.hi = N3.frac (1684914920543) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2343201341503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144178085951 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.lo) - (1 : Rat)) = N3.frac (144178085951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908509707377659840869 : Int) * (144178085951 : Int) * (688827421914352247064032706560000 : Int) = (130987190677614099354051664531419 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.lo) - (1 : Rat))) = N3.frac (130987190677614099354051664531419) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (1684914920541 : Int) * (2152585693482350772075102208 : Int) = (367325203294931330734453125 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082F00AtanValue.lo) = N3.frac (367325203294931330734453125) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((130987190677614099354051664531419 : Int) * 2152585693482350772075102208 + (367325203294931330734453125 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (248531255731992125189076664531419 : Int) * 688827421914352247064032706560000 * 2152585693482350772075102208 := rfl
  have hBridge57 : ((q11EdgeS001G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F00AtanValue.lo)) = N3.frac (248531255731992125189076664531419) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2343201341505 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144178085953 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.hi) - (1 : Rat)) = N3.frac (144178085953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908509707377659840869 : Int) * (144178085953 : Int) * (688827421914352247064032706560000 : Int) = (130987190679431118768806984213157 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.hi) - (1 : Rat))) = N3.frac (130987190679431118768806984213157) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (1684914920543 : Int) * (2152585693482350772075102208 : Int) = (367325203295367347056484375 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082F00AtanValue.hi) = N3.frac (367325203295367347056484375) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((130987190679431118768806984213157 : Int) * 2152585693482350772075102208 + (367325203295367347056484375 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (248531255733948669826881984213157 : Int) * 688827421914352247064032706560000 * 2152585693482350772075102208 := rfl
  have hBridge77 : ((q11EdgeS001G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F00AtanValue.hi)) = N3.frac (248531255733948669826881984213157) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (396707501544 : Int) * 688827421914352247064032706560000 ≤ (248531255731992125189076664531419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458558477940630788879490056454144 rfl
  have hInt80 : (248531255731992125189076664531419 : Int) * 1099511627776 < ((396707501544 : Int)+1) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230268943973721458184542650105855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F00AtanValue.lo))) = N3.frac (396707501544) 1099511627776 := root129_rdn_cert (396707501544 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((396707501548 : Int)-1) * 688827421914352247064032706560000 < (248531255733948669826881984213157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543319791727305439147190577528831 rfl
  have hInt84 : (248531255733948669826881984213157 : Int) * 1099511627776 ≤ (396707501548 : Int) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145507630187046807916842129031168 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F00AtanValue.hi))) = N3.frac (396707501548) 1099511627776 := root129_rup_cert (396707501548 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082F00.g.lo = N3.frac (49588437693) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (396707501544 : Int) * 137438953472 = (49588437693 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F00AtanValue.lo))) = q11EdgeS001G023082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082F00.g.hi = N3.frac (99176875387) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (396707501548 : Int) * 274877906944 = (99176875387 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F00AtanValue.hi))) = q11EdgeS001G023082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082F00.l.lo = N3.frac (2343201341503) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2343201341503 : Int) * 2199023255552 = (2343201341503 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.lo) = q11EdgeS001G023082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082F00.l.hi = N3.frac (2343201341505) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2343201341505 : Int) * 2199023255552 = (2343201341505 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F00LogValue.hi) = q11EdgeS001G023082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082F00.a.lo = N3.frac (1684914920541) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1684914920541 : Int) * 1099511627776 = (1684914920541 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G023082F00AtanValue.lo = q11EdgeS001G023082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082F00.a.hi = N3.frac (1684914920543) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1684914920543 : Int) * 1099511627776 = (1684914920543 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G023082F00AtanValue.hi = q11EdgeS001G023082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082F00_exact : edge (q11EdgeS001G023082X + frequencyEdge 0) q11EdgeS001G023082Y = q11EdgeS001G023082F00 := by
  rw [q11EdgeS001G023082F00U_exact]
  exact q11EdgeS001G023082F00AtU_exact

end Li2Lean.P0.Q11Data
end
