/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G031.Coordinates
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
def q11EdgeS001G031082P05U : Rat := ((152831061607787110517 : Rat) / 100301344510547102500)
def q11EdgeS001G031082P05LogArgument : Rat := ((23515361466939225316304908784603972007289 : Rat) / 10060359710623457372769863871145506250000)
def q11EdgeS001G031082P05AtanArgument : Rat := ((152831061607787110517 : Rat) / 12570921795000000000)
theorem q11EdgeS001G031082P05U_exact : q11EdgeS001G031082X - pinnedEdge 5 = q11EdgeS001G031082P05U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 32 - (28 : Int) * 200602689021094205000) * (100301344510547102500 : Int) = (152831061607787110517 : Int) * 200602689021094205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G031082X - pinnedEdge 5) = N3.frac (152831061607787110517) (100301344510547102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082P05U = N3.frac (152831061607787110517) (100301344510547102500) := rfl
  have hInt9 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (152831061607787110517 : Int) * 100301344510547102500 = (152831061607787110517 : Int) * 100301344510547102500 := rfl
  have hBridge12 : (q11EdgeS001G031082X - pinnedEdge 5) = q11EdgeS001G031082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082P05LogArgument_exact : q11EdgeS001G031082P05U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082P05LogArgument := by
  have hBridge1 : q11EdgeS001G031082P05U = N3.frac (152831061607787110517) (100301344510547102500) := rfl
  have hInt2 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152831061607787110517 : Int) * (152831061607787110517 : Int) * (10060359710623457372769863871145506250000 : Int) = (23357333392163219294279908784603972007289 : Int) * 100301344510547102500 * 100301344510547102500 := rfl
  have hBridge6 : (q11EdgeS001G031082P05U * q11EdgeS001G031082P05U) = N3.frac (23357333392163219294279908784603972007289) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05U ^ 2) = (q11EdgeS001G031082P05U * q11EdgeS001G031082P05U) := pow_two q11EdgeS001G031082P05U
  have hBridge8 : (q11EdgeS001G031082P05U ^ 2) = N3.frac (23357333392163219294279908784603972007289) (10060359710623457372769863871145506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt10 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5028368718000000 : Int) * (5028368718000000 : Int) * (1609657553699753179643178219383281 : Int) = (25284491964160963524000000000000 : Int) * 40120537804218841 * 40120537804218841 := rfl
  have hBridge14 : (q11EdgeS001G031082Y * q11EdgeS001G031082Y) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G031082Y ^ 2) = (q11EdgeS001G031082Y * q11EdgeS001G031082Y) := pow_two q11EdgeS001G031082Y
  have hBridge16 : (q11EdgeS001G031082Y ^ 2) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := hBridge15.trans hBridge14
  have hInt17 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23357333392163219294279908784603972007289 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 10060359710623457372769863871145506250000) * (10060359710623457372769863871145506250000 : Int) = (23515361466939225316304908784603972007289 : Int) * 10060359710623457372769863871145506250000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082P05U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (23515361466939225316304908784603972007289) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082P05LogArgument = N3.frac (23515361466939225316304908784603972007289) (10060359710623457372769863871145506250000) := rfl
  have hInt23 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23515361466939225316304908784603972007289 : Int) * 10060359710623457372769863871145506250000 = (23515361466939225316304908784603972007289 : Int) * 10060359710623457372769863871145506250000 := rfl
  have hBridge26 : ((q11EdgeS001G031082P05U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082P05AtanArgument_exact : q11EdgeS001G031082P05U / q11EdgeS001G031082Y = q11EdgeS001G031082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G031082P05U = N3.frac (152831061607787110517) (100301344510547102500) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152831061607787110517 : Int) * 40120537804218841 * (12570921795000000000 : Int) = (152831061607787110517 : Int) * 100301344510547102500 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082P05U / q11EdgeS001G031082Y) = N3.frac (152831061607787110517) (12570921795000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082P05AtanArgument = N3.frac (152831061607787110517) (12570921795000000000) := rfl
  have hInt10 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (152831061607787110517 : Int) * 12570921795000000000 = (152831061607787110517 : Int) * 12570921795000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082P05U / q11EdgeS001G031082Y) = q11EdgeS001G031082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082P05LogK : Int := 1
def q11EdgeS001G031082P05LogDown : Rat := ((160626794841 : Rat) / 137438953472)
def q11EdgeS001G031082P05LogUp : Rat := ((1285014358729 : Rat) / 1099511627776)
def q11EdgeS001G031082P05LogY : Rat := ((23187841369 : Rat) / 298065748313)
theorem q11EdgeS001G031082P05LogK_exact : logRed q11EdgeS001G031082P05LogArgument = q11EdgeS001G031082P05LogK := by
  have hBridge1 : q11EdgeS001G031082P05LogArgument = N3.frac (23515361466939225316304908784603972007289) (10060359710623457372769863871145506250000) := rfl
  have hInt2 : (10060359710623457372769863871145506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-202290050864996947790686953977408850391 : Int) * 23515361466939225316304908784603972007289 + (472838328259052934938492676675734602106 : Int) * 10060359710623457372769863871145506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082P05LogArgument.num = (23515361466939225316304908784603972007289 : Int) ∧ q11EdgeS001G031082P05LogArgument.den = (10060359710623457372769863871145506250000 : Nat) := N3.canonical hInt2 (-202290050864996947790686953977408850391) (472838328259052934938492676675734602106) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23515361466939225316304908784603972007289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23515361466939225316304908784603972007289 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23515361466939225316304908784603972007289 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10060359710623457372769863871145506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10060359710623457372769863871145506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10060359710623457372769863871145506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23515361466939225316304908784603972007289 : Int) * 1 * (40241438842493829491079455484582025000000 : Int) = (23515361466939225316304908784603972007289 : Int) * 10060359710623457372769863871145506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082P05LogArgument / pow2z (2 : Int)) = N3.frac (23515361466939225316304908784603972007289) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23515361466939225316304908784603972007289 : Int) * 3 ≤ (4 : Int) * 40241438842493829491079455484582025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90419670969157642015403095584516183978133 rfl
  have hBridge42 : (q11EdgeS001G031082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23515361466939225316304908784603972007289 : Int) * 3 < (2 : Int) * 40241438842493829491079455484582025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9936793284169983033244184615352133978132 rfl
  have hBridge46 : (q11EdgeS001G031082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G031082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23515361466939225316304908784603972007289 : Int) - (Nat.log2 10060359710623457372769863871145506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G031082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS001G031082P05LogDown_exact : rdn (q11EdgeS001G031082P05LogArgument / pow2z q11EdgeS001G031082P05LogK) = q11EdgeS001G031082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P05LogArgument = N3.frac (23515361466939225316304908784603972007289) (10060359710623457372769863871145506250000) := rfl
  have hInt10 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20120719421246914745539727742291012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23515361466939225316304908784603972007289 : Int) * 1 * (20120719421246914745539727742291012500000 : Int) = (23515361466939225316304908784603972007289 : Int) * 10060359710623457372769863871145506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P05LogArgument / pow2z q11EdgeS001G031082P05LogK) = N3.frac (23515361466939225316304908784603972007289) (20120719421246914745539727742291012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20120719421246914745539727742291012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1285014358728 : Int) * 20120719421246914745539727742291012500000 ≤ (23515361466939225316304908784603972007289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15755386106618188291318356004134426859264 rfl
  have hInt18 : (23515361466939225316304908784603972007289 : Int) * 1099511627776 < ((1285014358728 : Int)+1) * 20120719421246914745539727742291012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4365333314628726454221371738156585640735 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082P05LogArgument / pow2z q11EdgeS001G031082P05LogK)) = N3.frac (1285014358728) 1099511627776 := root129_rdn_cert (1285014358728 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P05LogDown = N3.frac (160626794841) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285014358728 : Int) * 137438953472 = (160626794841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082P05LogArgument / pow2z q11EdgeS001G031082P05LogK)) = q11EdgeS001G031082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P05LogUp_exact : rup (q11EdgeS001G031082P05LogArgument / pow2z q11EdgeS001G031082P05LogK) = q11EdgeS001G031082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P05LogArgument = N3.frac (23515361466939225316304908784603972007289) (10060359710623457372769863871145506250000) := rfl
  have hInt10 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20120719421246914745539727742291012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23515361466939225316304908784603972007289 : Int) * 1 * (20120719421246914745539727742291012500000 : Int) = (23515361466939225316304908784603972007289 : Int) * 10060359710623457372769863871145506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P05LogArgument / pow2z q11EdgeS001G031082P05LogK) = N3.frac (23515361466939225316304908784603972007289) (20120719421246914745539727742291012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20120719421246914745539727742291012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1285014358729 : Int)-1) * 20120719421246914745539727742291012500000 < (23515361466939225316304908784603972007289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15755386106618188291318356004134426859263 rfl
  have hInt18 : (23515361466939225316304908784603972007289 : Int) * 1099511627776 ≤ (1285014358729 : Int) * 20120719421246914745539727742291012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4365333314628726454221371738156585640736 rfl
  have hBridge19 : (rup (q11EdgeS001G031082P05LogArgument / pow2z q11EdgeS001G031082P05LogK)) = N3.frac (1285014358729) 1099511627776 := root129_rup_cert (1285014358729 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P05LogUp = N3.frac (1285014358729) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285014358729 : Int) * 1099511627776 = (1285014358729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082P05LogArgument / pow2z q11EdgeS001G031082P05LogK)) = q11EdgeS001G031082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P05LogY_exact : logCoordinate q11EdgeS001G031082P05LogDown = q11EdgeS001G031082P05LogY := by
  have hBridge1 : q11EdgeS001G031082P05LogDown = N3.frac (160626794841) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((160626794841 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (23187841369 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082P05LogDown - (1 : Rat)) = N3.frac (23187841369) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((160626794841 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (298065748313 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082P05LogDown + (1 : Rat)) = N3.frac (298065748313) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23187841369 : Int) * 137438953472 * (298065748313 : Int) = (23187841369 : Int) * 137438953472 * (298065748313 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082P05LogDown - (1 : Rat)) / (q11EdgeS001G031082P05LogDown + (1 : Rat))) = N3.frac (23187841369) (298065748313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082P05LogDown = ((q11EdgeS001G031082P05LogDown - (1 : Rat)) / (q11EdgeS001G031082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082P05LogDown = N3.frac (23187841369) (298065748313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt23 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23187841369 : Int) * 298065748313 = (23187841369 : Int) * 298065748313 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082P05LogDown = q11EdgeS001G031082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082P05LogH0 : Rat := ((249581079687779633765818216839088778482587590138415319928697512079414980896260612322537273647115681073714515018850396 : Rat) / 249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205)
def q11EdgeS001G031082P05LogH1 : Rat := ((937926508623959493931633898830368921556486810178119412215975027509401485677546752918640701231 : Rat) / 2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445)
def q11EdgeS001G031082P05LogH2 : Rat := ((6338655146035050762292327160857842704741322548170084093217912942111456 : Rat) / 31556218184690032290723877848992064770794817109086295344749977996969405)
def q11EdgeS001G031082P05LogH3 : Rat := ((71374049871046581175240257547510568437302705805 : Rat) / 497266085343619781660085437842961767978984584543)
def q11EdgeS001G031082P05LogH4 : Rat := ((89283107034314586904828 : Rat) / 799588712856497961113721)
def q11EdgeS001G031082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P05LogP1 : Rat := ((537675987353907794161 : Rat) / 88843190317388662345969)
def q11EdgeS001G031082P05LogP2 : Rat := ((289095467376999614190267750581904745693921 : Rat) / 7893112465771742566033102187983520126650548961)
def q11EdgeS001G031082P05LogP3 : Rat := ((155439690861467707819708688633021152243380206285380244376995281 : Rat) / 701249292993111828682752841088712550462107046868584340994443955488209)
def q11EdgeS001G031082P05LogP4 : Rat := ((83576189257925848188439273518641281500055207046464671986610207756606870591816354241 : Rat) / 62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521)
def q11EdgeS001G031082P05LogP5 : Rat := ((44936910078532342782186048797173915081770700852716042896568350136004283271302802334478217414837287386801 : Rat) / 5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849)
def q11EdgeS001G031082P05LogP6 : Rat := ((24161497495108647639138800518989641817561374865943638675930463059558845117325703260051047565416214182289318699382569896268961 : Rat) / 491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681)
theorem q11EdgeS001G031082P05LogH6_exact : hsum (q11EdgeS001G031082P05LogY ^ 2) 6 0 = q11EdgeS001G031082P05LogH6 := by
  have hBridge1 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt2 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge6 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge8 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082P05LogH5_exact : hsum (q11EdgeS001G031082P05LogY ^ 2) 5 1 = q11EdgeS001G031082P05LogH5 := by
  have hBridge1 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt2 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge6 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge8 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (537675987353907794161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88843190317388662345969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH6)) = q11EdgeS001G031082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 5 0 q11EdgeS001G031082P05LogH6 q11EdgeS001G031082P05LogH5 q11EdgeS001G031082P05LogH6_exact hBridge32
theorem q11EdgeS001G031082P05LogH4_exact : hsum (q11EdgeS001G031082P05LogY ^ 2) 4 2 = q11EdgeS001G031082P05LogH4 := by
  have hBridge1 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt2 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge6 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge8 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P05LogH4 = N3.frac (89283107034314586904828) (799588712856497961113721) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (537675987353907794161 : Int) * (1 : Int) * (88843190317388662345969 : Int) = (48879635213991617651 : Int) * 88843190317388662345969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH5) = N3.frac (48879635213991617651) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (799588712856497961113721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88843190317388662345969 + (48879635213991617651 : Int) * 9) * (799588712856497961113721 : Int) = (89283107034314586904828 : Int) * 9 * 88843190317388662345969 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH5)) = N3.frac (89283107034314586904828) (799588712856497961113721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (799588712856497961113721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799588712856497961113721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89283107034314586904828 : Int) * 799588712856497961113721 = (89283107034314586904828 : Int) * 799588712856497961113721 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH5)) = q11EdgeS001G031082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 4 1 q11EdgeS001G031082P05LogH5 q11EdgeS001G031082P05LogH4 q11EdgeS001G031082P05LogH5_exact hBridge32
theorem q11EdgeS001G031082P05LogH3_exact : hsum (q11EdgeS001G031082P05LogY ^ 2) 3 3 = q11EdgeS001G031082P05LogH3 := by
  have hBridge1 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt2 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge6 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge8 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P05LogH3 = N3.frac (71374049871046581175240257547510568437302705805) (497266085343619781660085437842961767978984584543) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P05LogH4 = N3.frac (89283107034314586904828) (799588712856497961113721) := rfl
  have hInt19 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (799588712856497961113721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71038012191945683094297919691851681139854940649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (537675987353907794161 : Int) * (89283107034314586904828 : Int) * (71038012191945683094297919691851681139854940649 : Int) = (48005382728699725848905407951269613921109308 : Int) * 88843190317388662345969 * 799588712856497961113721 := rfl
  have hBridge23 : ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH4) = N3.frac (48005382728699725848905407951269613921109308) (71038012191945683094297919691851681139854940649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71038012191945683094297919691851681139854940649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (497266085343619781660085437842961767978984584543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71038012191945683094297919691851681139854940649 + (48005382728699725848905407951269613921109308 : Int) * 7) * (497266085343619781660085437842961767978984584543 : Int) = (71374049871046581175240257547510568437302705805 : Int) * 7 * 71038012191945683094297919691851681139854940649 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH4)) = N3.frac (71374049871046581175240257547510568437302705805) (497266085343619781660085437842961767978984584543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (497266085343619781660085437842961767978984584543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497266085343619781660085437842961767978984584543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71374049871046581175240257547510568437302705805 : Int) * 497266085343619781660085437842961767978984584543 = (71374049871046581175240257547510568437302705805 : Int) * 497266085343619781660085437842961767978984584543 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH4)) = q11EdgeS001G031082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 3 2 q11EdgeS001G031082P05LogH4 q11EdgeS001G031082P05LogH3 q11EdgeS001G031082P05LogH4_exact hBridge32
theorem q11EdgeS001G031082P05LogH2_exact : hsum (q11EdgeS001G031082P05LogY ^ 2) 2 4 = q11EdgeS001G031082P05LogH2 := by
  have hBridge1 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt2 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge6 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge8 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P05LogH2 = N3.frac (6338655146035050762292327160857842704741322548170084093217912942111456) (31556218184690032290723877848992064770794817109086295344749977996969405) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P05LogH3 = N3.frac (71374049871046581175240257547510568437302705805) (497266085343619781660085437842961767978984584543) := rfl
  have hInt19 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (497266085343619781660085437842961767978984584543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6311243636938006458144775569798412954158963421817259068949995599393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (537675987353907794161 : Int) * (71374049871046581175240257547510568437302705805 : Int) * (6311243636938006458144775569798412954158963421817259068949995599393881 : Int) = (5482301819408860829510318211885950116471825270565004853583468543515 : Int) * 88843190317388662345969 * 497266085343619781660085437842961767978984584543 := rfl
  have hBridge23 : ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH3) = N3.frac (5482301819408860829510318211885950116471825270565004853583468543515) (6311243636938006458144775569798412954158963421817259068949995599393881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6311243636938006458144775569798412954158963421817259068949995599393881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31556218184690032290723877848992064770794817109086295344749977996969405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6311243636938006458144775569798412954158963421817259068949995599393881 + (5482301819408860829510318211885950116471825270565004853583468543515 : Int) * 5) * (31556218184690032290723877848992064770794817109086295344749977996969405 : Int) = (6338655146035050762292327160857842704741322548170084093217912942111456 : Int) * 5 * 6311243636938006458144775569798412954158963421817259068949995599393881 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH3)) = N3.frac (6338655146035050762292327160857842704741322548170084093217912942111456) (31556218184690032290723877848992064770794817109086295344749977996969405) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31556218184690032290723877848992064770794817109086295344749977996969405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31556218184690032290723877848992064770794817109086295344749977996969405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6338655146035050762292327160857842704741322548170084093217912942111456 : Int) * 31556218184690032290723877848992064770794817109086295344749977996969405 = (6338655146035050762292327160857842704741322548170084093217912942111456 : Int) * 31556218184690032290723877848992064770794817109086295344749977996969405 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH3)) = q11EdgeS001G031082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 2 3 q11EdgeS001G031082P05LogH3 q11EdgeS001G031082P05LogH2 q11EdgeS001G031082P05LogH3_exact hBridge32
theorem q11EdgeS001G031082P05LogH1_exact : hsum (q11EdgeS001G031082P05LogY ^ 2) 1 5 = q11EdgeS001G031082P05LogH1 := by
  have hBridge1 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt2 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge6 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge8 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P05LogH1 = N3.frac (937926508623959493931633898830368921556486810178119412215975027509401485677546752918640701231) (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P05LogH2 = N3.frac (6338655146035050762292327160857842704741322548170084093217912942111456) (31556218184690032290723877848992064770794817109086295344749977996969405) := rfl
  have hInt19 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31556218184690032290723877848992064770794817109086295344749977996969405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (537675987353907794161 : Int) * (6338655146035050762292327160857842704741322548170084093217912942111456 : Int) * (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 : Int) = (3408142664140324515891165529213687404317087112904812487822627475710476438441871078768008416 : Int) * 88843190317388662345969 * 31556218184690032290723877848992064770794817109086295344749977996969405 := rfl
  have hBridge23 : ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH2) = N3.frac (3408142664140324515891165529213687404317087112904812487822627475710476438441871078768008416) (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 + (3408142664140324515891165529213687404317087112904812487822627475710476438441871078768008416 : Int) * 3) * (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 : Int) = (937926508623959493931633898830368921556486810178119412215975027509401485677546752918640701231 : Int) * 3 * 2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH2)) = N3.frac (937926508623959493931633898830368921556486810178119412215975027509401485677546752918640701231) (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (937926508623959493931633898830368921556486810178119412215975027509401485677546752918640701231 : Int) * 2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 = (937926508623959493931633898830368921556486810178119412215975027509401485677546752918640701231 : Int) * 2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH2)) = q11EdgeS001G031082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 1 4 q11EdgeS001G031082P05LogH2 q11EdgeS001G031082P05LogH1 q11EdgeS001G031082P05LogH2_exact hBridge32
theorem q11EdgeS001G031082P05LogH0_exact : hsum (q11EdgeS001G031082P05LogY ^ 2) 0 6 = q11EdgeS001G031082P05LogH0 := by
  have hBridge1 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt2 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge6 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge8 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P05LogH0 = N3.frac (249581079687779633765818216839088778482587590138415319928697512079414980896260612322537273647115681073714515018850396) (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P05LogH1 = N3.frac (937926508623959493931633898830368921556486810178119412215975027509401485677546752918640701231) (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445) := rfl
  have hInt19 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (537675987353907794161 : Int) * (937926508623959493931633898830368921556486810178119412215975027509401485677546752918640701231 : Int) * (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 : Int) = (504300561589790934499945415007435173945677724860906690517913594768079194502654887599652075584134259268177447312191 : Int) * 88843190317388662345969 * 2803555097879457508247228199903465702456509169195643799184457200101073027717314645519618078445 := rfl
  have hBridge23 : ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH1) = N3.frac (504300561589790934499945415007435173945677724860906690517913594768079194502654887599652075584134259268177447312191) (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 + (504300561589790934499945415007435173945677724860906690517913594768079194502654887599652075584134259268177447312191 : Int) * 1) * (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 : Int) = (249581079687779633765818216839088778482587590138415319928697512079414980896260612322537273647115681073714515018850396 : Int) * 1 * 249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH1)) = N3.frac (249581079687779633765818216839088778482587590138415319928697512079414980896260612322537273647115681073714515018850396) (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249581079687779633765818216839088778482587590138415319928697512079414980896260612322537273647115681073714515018850396 : Int) * 249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 = (249581079687779633765818216839088778482587590138415319928697512079414980896260612322537273647115681073714515018850396 : Int) * 249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P05LogY ^ 2) * q11EdgeS001G031082P05LogH1)) = q11EdgeS001G031082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 0 5 q11EdgeS001G031082P05LogH1 q11EdgeS001G031082P05LogH0 q11EdgeS001G031082P05LogH1_exact hBridge32
theorem q11EdgeS001G031082P05LogP0_exact : (q11EdgeS001G031082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P05LogP0 := by
  have hBridge1 : q11EdgeS001G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082P05LogP1_exact : (q11EdgeS001G031082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P05LogP1 := by
  have hBridge1 : q11EdgeS001G031082P05LogP1 = N3.frac (537675987353907794161) (88843190317388662345969) := rfl
  have hBridge2 : q11EdgeS001G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt4 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge8 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge10 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (537675987353907794161 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 1 * 88843190317388662345969 := rfl
  have hBridge15 : (q11EdgeS001G031082P05LogP0 * (q11EdgeS001G031082P05LogY ^ 2)) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (537675987353907794161 : Int) * 88843190317388662345969 = (537675987353907794161 : Int) * 88843190317388662345969 := rfl
  have hBridge19 : (q11EdgeS001G031082P05LogP0 * (q11EdgeS001G031082P05LogY ^ 2)) = q11EdgeS001G031082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 0 q11EdgeS001G031082P05LogP0 q11EdgeS001G031082P05LogP1 q11EdgeS001G031082P05LogP0_exact hBridge19
theorem q11EdgeS001G031082P05LogP2_exact : (q11EdgeS001G031082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P05LogP2 := by
  have hBridge1 : q11EdgeS001G031082P05LogP2 = N3.frac (289095467376999614190267750581904745693921) (7893112465771742566033102187983520126650548961) := rfl
  have hBridge2 : q11EdgeS001G031082P05LogP1 = N3.frac (537675987353907794161) (88843190317388662345969) := rfl
  have hBridge3 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt4 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge8 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge10 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge9.trans hBridge8
  have hInt11 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7893112465771742566033102187983520126650548961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (537675987353907794161 : Int) * (537675987353907794161 : Int) * (7893112465771742566033102187983520126650548961 : Int) = (289095467376999614190267750581904745693921 : Int) * 88843190317388662345969 * 88843190317388662345969 := rfl
  have hBridge15 : (q11EdgeS001G031082P05LogP1 * (q11EdgeS001G031082P05LogY ^ 2)) = N3.frac (289095467376999614190267750581904745693921) (7893112465771742566033102187983520126650548961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7893112465771742566033102187983520126650548961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7893112465771742566033102187983520126650548961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289095467376999614190267750581904745693921 : Int) * 7893112465771742566033102187983520126650548961 = (289095467376999614190267750581904745693921 : Int) * 7893112465771742566033102187983520126650548961 := rfl
  have hBridge19 : (q11EdgeS001G031082P05LogP1 * (q11EdgeS001G031082P05LogY ^ 2)) = q11EdgeS001G031082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 1 q11EdgeS001G031082P05LogP1 q11EdgeS001G031082P05LogP2 q11EdgeS001G031082P05LogP1_exact hBridge19
theorem q11EdgeS001G031082P05LogP3_exact : (q11EdgeS001G031082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P05LogP3 := by
  have hBridge1 : q11EdgeS001G031082P05LogP3 = N3.frac (155439690861467707819708688633021152243380206285380244376995281) (701249292993111828682752841088712550462107046868584340994443955488209) := rfl
  have hBridge2 : q11EdgeS001G031082P05LogP2 = N3.frac (289095467376999614190267750581904745693921) (7893112465771742566033102187983520126650548961) := rfl
  have hBridge3 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt4 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge8 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge10 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge9.trans hBridge8
  have hInt11 : (7893112465771742566033102187983520126650548961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (701249292993111828682752841088712550462107046868584340994443955488209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289095467376999614190267750581904745693921 : Int) * (537675987353907794161 : Int) * (701249292993111828682752841088712550462107046868584340994443955488209 : Int) = (155439690861467707819708688633021152243380206285380244376995281 : Int) * 7893112465771742566033102187983520126650548961 * 88843190317388662345969 := rfl
  have hBridge15 : (q11EdgeS001G031082P05LogP2 * (q11EdgeS001G031082P05LogY ^ 2)) = N3.frac (155439690861467707819708688633021152243380206285380244376995281) (701249292993111828682752841088712550462107046868584340994443955488209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (701249292993111828682752841088712550462107046868584340994443955488209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (701249292993111828682752841088712550462107046868584340994443955488209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155439690861467707819708688633021152243380206285380244376995281 : Int) * 701249292993111828682752841088712550462107046868584340994443955488209 = (155439690861467707819708688633021152243380206285380244376995281 : Int) * 701249292993111828682752841088712550462107046868584340994443955488209 := rfl
  have hBridge19 : (q11EdgeS001G031082P05LogP2 * (q11EdgeS001G031082P05LogY ^ 2)) = q11EdgeS001G031082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 2 q11EdgeS001G031082P05LogP2 q11EdgeS001G031082P05LogP3 q11EdgeS001G031082P05LogP2_exact hBridge19
theorem q11EdgeS001G031082P05LogP4_exact : (q11EdgeS001G031082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P05LogP4 := by
  have hBridge1 : q11EdgeS001G031082P05LogP4 = N3.frac (83576189257925848188439273518641281500055207046464671986610207756606870591816354241) (62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521) := rfl
  have hBridge2 : q11EdgeS001G031082P05LogP3 = N3.frac (155439690861467707819708688633021152243380206285380244376995281) (701249292993111828682752841088712550462107046868584340994443955488209) := rfl
  have hBridge3 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt4 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge8 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge10 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge9.trans hBridge8
  have hInt11 : (701249292993111828682752841088712550462107046868584340994443955488209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155439690861467707819708688633021152243380206285380244376995281 : Int) * (537675987353907794161 : Int) * (62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521 : Int) = (83576189257925848188439273518641281500055207046464671986610207756606870591816354241 : Int) * 701249292993111828682752841088712550462107046868584340994443955488209 * 88843190317388662345969 := rfl
  have hBridge15 : (q11EdgeS001G031082P05LogP3 * (q11EdgeS001G031082P05LogY ^ 2)) = N3.frac (83576189257925848188439273518641281500055207046464671986610207756606870591816354241) (62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83576189257925848188439273518641281500055207046464671986610207756606870591816354241 : Int) * 62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521 = (83576189257925848188439273518641281500055207046464671986610207756606870591816354241 : Int) * 62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521 := rfl
  have hBridge19 : (q11EdgeS001G031082P05LogP3 * (q11EdgeS001G031082P05LogY ^ 2)) = q11EdgeS001G031082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 3 q11EdgeS001G031082P05LogP3 q11EdgeS001G031082P05LogP4 q11EdgeS001G031082P05LogP3_exact hBridge19
theorem q11EdgeS001G031082P05LogP5_exact : (q11EdgeS001G031082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P05LogP5 := by
  have hBridge1 : q11EdgeS001G031082P05LogP5 = N3.frac (44936910078532342782186048797173915081770700852716042896568350136004283271302802334478217414837287386801) (5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849) := rfl
  have hBridge2 : q11EdgeS001G031082P05LogP4 = N3.frac (83576189257925848188439273518641281500055207046464671986610207756606870591816354241) (62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521) := rfl
  have hBridge3 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt4 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge8 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge10 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge9.trans hBridge8
  have hInt11 : (62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83576189257925848188439273518641281500055207046464671986610207756606870591816354241 : Int) * (537675987353907794161 : Int) * (5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849 : Int) = (44936910078532342782186048797173915081770700852716042896568350136004283271302802334478217414837287386801 : Int) * 62301224397321277961049515553410348943477981537680973315210160002246067282606992122658179521 * 88843190317388662345969 := rfl
  have hBridge15 : (q11EdgeS001G031082P05LogP4 * (q11EdgeS001G031082P05LogY ^ 2)) = N3.frac (44936910078532342782186048797173915081770700852716042896568350136004283271302802334478217414837287386801) (5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44936910078532342782186048797173915081770700852716042896568350136004283271302802334478217414837287386801 : Int) * 5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849 = (44936910078532342782186048797173915081770700852716042896568350136004283271302802334478217414837287386801 : Int) * 5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849 := rfl
  have hBridge19 : (q11EdgeS001G031082P05LogP4 * (q11EdgeS001G031082P05LogY ^ 2)) = q11EdgeS001G031082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 4 q11EdgeS001G031082P05LogP4 q11EdgeS001G031082P05LogP5 q11EdgeS001G031082P05LogP4_exact hBridge19
theorem q11EdgeS001G031082P05LogP6_exact : (q11EdgeS001G031082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P05LogP6 := by
  have hBridge1 : q11EdgeS001G031082P05LogP6 = N3.frac (24161497495108647639138800518989641817561374865943638675930463059558845117325703260051047565416214182289318699382569896268961) (491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681) := rfl
  have hBridge2 : q11EdgeS001G031082P05LogP5 = N3.frac (44936910078532342782186048797173915081770700852716042896568350136004283271302802334478217414837287386801) (5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849) := rfl
  have hBridge3 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hInt4 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge8 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge10 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge9.trans hBridge8
  have hInt11 : (5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44936910078532342782186048797173915081770700852716042896568350136004283271302802334478217414837287386801 : Int) * (537675987353907794161 : Int) * (491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681 : Int) = (24161497495108647639138800518989641817561374865943638675930463059558845117325703260051047565416214182289318699382569896268961 : Int) * 5535039536137552062918183809424029851303153609190098071959546632992153371150176831887502701589589929209918612700849 * 88843190317388662345969 := rfl
  have hBridge15 : (q11EdgeS001G031082P05LogP5 * (q11EdgeS001G031082P05LogY ^ 2)) = N3.frac (24161497495108647639138800518989641817561374865943638675930463059558845117325703260051047565416214182289318699382569896268961) (491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24161497495108647639138800518989641817561374865943638675930463059558845117325703260051047565416214182289318699382569896268961 : Int) * 491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681 = (24161497495108647639138800518989641817561374865943638675930463059558845117325703260051047565416214182289318699382569896268961 : Int) * 491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681 := rfl
  have hBridge19 : (q11EdgeS001G031082P05LogP5 * (q11EdgeS001G031082P05LogY ^ 2)) = q11EdgeS001G031082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05LogY ^ 2) 5 q11EdgeS001G031082P05LogP5 q11EdgeS001G031082P05LogP6 q11EdgeS001G031082P05LogP5_exact hBridge19
def q11EdgeS001G031082P05LogPositive : QI := ⟨((466770705111 : Rat) / 549755813888), ((58346338139 : Rat) / 68719476736)⟩
theorem q11EdgeS001G031082P05LogPositive_exact : logPos q11EdgeS001G031082P05LogArgument q11EdgeS001G031082P05LogK = q11EdgeS001G031082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082P05LogArgument q11EdgeS001G031082P05LogK q11EdgeS001G031082P05LogDown q11EdgeS001G031082P05LogUp q11EdgeS001G031082P05LogY q11EdgeS001G031082P05LogH0 q11EdgeS001G031082P05LogP6 q11EdgeS001G031082P05LogPositive
    q11EdgeS001G031082P05LogDown_exact q11EdgeS001G031082P05LogUp_exact q11EdgeS001G031082P05LogY_exact q11EdgeS001G031082P05LogH0_exact q11EdgeS001G031082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P05LogDown = N3.frac (160626794841) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G031082P05LogUp = N3.frac (1285014358729) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P05LogY = N3.frac (23187841369) (298065748313) := rfl
  have hBridge7 : q11EdgeS001G031082P05LogH0 = N3.frac (249581079687779633765818216839088778482587590138415319928697512079414980896260612322537273647115681073714515018850396) (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205) := rfl
  have hBridge8 : q11EdgeS001G031082P05LogP6 = N3.frac (24161497495108647639138800518989641817561374865943638675930463059558845117325703260051047565416214182289318699382569896268961) (491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (160626794841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160626794840 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (298065748313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298065748312 rfl
  have hInt15 : (0 : Int) * 298065748313 ≤ (23187841369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23187841369 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G031082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23187841369 : Int) * (249581079687779633765818216839088778482587590138415319928697512079414980896260612322537273647115681073714515018850396 : Int) * (74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 : Int) = (5787246484503982195590708906555235193962221568777563191546022300882435907344656523817800964919062497129687769849871027190832124 : Int) * 298065748313 * 249076779126189842831318271424081343308641912413554413238179598484646901701757957434937621571531546814446337571538205 := rfl
  have hBridge21 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0) = N3.frac (5787246484503982195590708906555235193962221568777563191546022300882435907344656523817800964919062497129687769849871027190832124) (74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5787246484503982195590708906555235193962221568777563191546022300882435907344656523817800964919062497129687769849871027190832124 : Int) * (74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 : Int) = (11574492969007964391181417813110470387924443137555126383092044601764871814689313047635601929838124994259375539699742054381664248 : Int) * 1 * 74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) = N3.frac (11574492969007964391181417813110470387924443137555126383092044601764871814689313047635601929838124994259375539699742054381664248) (74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146574001905610077547935808800273824982461994493388675756720522537469601198739102096647687573249951643608415572516777800095940152269960996233373052153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23187841369 : Int) * (24161497495108647639138800518989641817561374865943638675930463059558845117325703260051047565416214182289318699382569896268961 : Int) * (146574001905610077547935808800273824982461994493388675756720522537469601198739102096647687573249951643608415572516777800095940152269960996233373052153 : Int) = (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609 : Int) * 298065748313 * 491750570923339198467482549118497799043894783216250693152552555554691414291992682846785796542466185433075992119577564701155002891538027681 := rfl
  have hBridge31 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) = N3.frac (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609) (146574001905610077547935808800273824982461994493388675756720522537469601198739102096647687573249951643608415572516777800095940152269960996233373052153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (298065748313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23187841369 : Int) * (23187841369 : Int) * (88843190317388662345969 : Int) = (537675987353907794161 : Int) * 298065748313 * 298065748313 := rfl
  have hBridge36 : (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) = N3.frac (537675987353907794161) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G031082P05LogY ^ 2) = (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogY) := pow_two q11EdgeS001G031082P05LogY
  have hBridge38 : (q11EdgeS001G031082P05LogY ^ 2) = N3.frac (537675987353907794161) (88843190317388662345969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 88843190317388662345969 - (537675987353907794161 : Int) * 1) * (88843190317388662345969 : Int) = (88305514330034754551808 : Int) * 1 * 88843190317388662345969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2)) = N3.frac (88305514330034754551808) (88843190317388662345969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (146574001905610077547935808800273824982461994493388675756720522537469601198739102096647687573249951643608415572516777800095940152269960996233373052153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88843190317388662345969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (145686940996231774207730227774304246070714427726426513820008107266766768879566116134260612367755841741619921056078574976674851502542167248328768618496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (88305514330034754551808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609 : Int) * 88843190317388662345969 * (145686940996231774207730227774304246070714427726426513820008107266766768879566116134260612367755841741619921056078574976674851502542167248328768618496 : Int) = (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609 : Int) * 146574001905610077547935808800273824982461994493388675756720522537469601198739102096647687573249951643608415572516777800095940152269960996233373052153 * (88305514330034754551808 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))) = N3.frac (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609) (145686940996231774207730227774304246070714427726426513820008107266766768879566116134260612367755841741619921056078574976674851502542167248328768618496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (145686940996231774207730227774304246070714427726426513820008107266766768879566116134260612367755841741619921056078574976674851502542167248328768618496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72843470498115887103865113887152123035357213863213256910004053633383384439783058067130306183877920870809960528039287488337425751271083624164384309248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609 : Int) * (72843470498115887103865113887152123035357213863213256910004053633383384439783058067130306183877920870809960528039287488337425751271083624164384309248 : Int) = (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609 : Int) * 1 * 145686940996231774207730227774304246070714427726426513820008107266766768879566116134260612367755841741619921056078574976674851502542167248328768618496 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2)))) = N3.frac (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609) (72843470498115887103865113887152123035357213863213256910004053633383384439783058067130306183877920870809960528039287488337425751271083624164384309248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G031082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G031082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G031082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G031082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1285014358729 : Int) * 137438953472 - (160626794841 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G031082P05LogUp - q11EdgeS001G031082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1285014358728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (160626794841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1285014358728 : Int) = (1 : Int) * 1099511627776 * (160626794841 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G031082P05LogUp - q11EdgeS001G031082P05LogDown) / q11EdgeS001G031082P05LogDown) = N3.frac (1) (1285014358728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (72843470498115887103865113887152123035357213863213256910004053633383384439783058067130306183877920870809960528039287488337425751271083624164384309248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (40468594721175492835480618826195623908531785479562920505557807574101880244323921148405725657709956039338866960021826382409680972928379791202435727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11574492969007964391181417813110470387924443137555126383092044601764871814689313047635601929838124994259375539699742054381664248 : Int) * 72843470498115887103865113887152123035357213863213256910004053633383384439783058067130306183877920870809960528039287488337425751271083624164384309248 - (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609 : Int) * 74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165) * (40468594721175492835480618826195623908531785479562920505557807574101880244323921148405725657709956039338866960021826382409680972928379791202435727360 : Int) = (6309207128009684499862588080533351583086521977429462760023556481323543826247987302164114768920809533789859600739079458647371117459235038227012327627 : Int) * 74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 * 72843470498115887103865113887152123035357213863213256910004053633383384439783058067130306183877920870809960528039287488337425751271083624164384309248 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))))) = N3.frac (6309207128009684499862588080533351583086521977429462760023556481323543826247987302164114768920809533789859600739079458647371117459235038227012327627) (40468594721175492835480618826195623908531785479562920505557807574101880244323921148405725657709956039338866960021826382409680972928379791202435727360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G031082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (40468594721175492835480618826195623908531785479562920505557807574101880244323921148405725657709956039338866960021826382409680972928379791202435727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3859385940663861545131742365474283591130426929432193804317265279207408928329841723290035787364001850065123268129522932282417390148962000961536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6309207128009684499862588080533351583086521977429462760023556481323543826247987302164114768920809533789859600739079458647371117459235038227012327627 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 40468594721175492835480618826195623908531785479562920505557807574101880244323921148405725657709956039338866960021826382409680972928379791202435727360) * (3859385940663861545131742365474283591130426929432193804317265279207408928329841723290035787364001850065123268129522932282417390148962000961536000000000000000000000 : Int) = (3276815362950855582876774515370027561966576671351207949404568899221386316352791570855459460242735371593702455955739101229463847285846749392567509073559815658631387 : Int) * 40468594721175492835480618826195623908531785479562920505557807574101880244323921148405725657709956039338866960021826382409680972928379791202435727360 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))))) + ((q11EdgeS001G031082P05LogK : Rat) * L2.lo)) = N3.frac (3276815362950855582876774515370027561966576671351207949404568899221386316352791570855459460242735371593702455955739101229463847285846749392567509073559815658631387) (3859385940663861545131742365474283591130426929432193804317265279207408928329841723290035787364001850065123268129522932282417390148962000961536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (72843470498115887103865113887152123035357213863213256910004053633383384439783058067130306183877920870809960528039287488337425751271083624164384309248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (364217352490579435519325569435760615176786069316066284550020268166916922198915290335651530919389604354049802640196437441687128756355418120821921546240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11574492969007964391181417813110470387924443137555126383092044601764871814689313047635601929838124994259375539699742054381664248 : Int) * 72843470498115887103865113887152123035357213863213256910004053633383384439783058067130306183877920870809960528039287488337425751271083624164384309248 + (560252971154070174876466862207266686619741998813044734112128775899764899701388600700429845789144824919452771264368428998239452626447609 : Int) * 74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165) * (364217352490579435519325569435760615176786069316066284550020268166916922198915290335651530919389604354049802640196437441687128756355418120821921546240 : Int) = (56782864152092763028474833426548928916400770463731362260200138779253015723990883368474046806294290102566627854900909655538983741423097738569375424733 : Int) * 74241256557639593760016739204288449761872606943301500105981635524216159597311438730447084184194961558734338967042742243793798165 * 72843470498115887103865113887152123035357213863213256910004053633383384439783058067130306183877920870809960528039287488337425751271083624164384309248 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))))) = N3.frac (56782864152092763028474833426548928916400770463731362260200138779253015723990883368474046806294290102566627854900909655538983741423097738569375424733) (364217352490579435519325569435760615176786069316066284550020268166916922198915290335651530919389604354049802640196437441687128756355418120821921546240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (364217352490579435519325569435760615176786069316066284550020268166916922198915290335651530919389604354049802640196437441687128756355418120821921546240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1285014358728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (121405784163526478506441856478586871725595356438688761516673422722305640732971763445217176973129868118016600880065479147229042918785139373607307182080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((56782864152092763028474833426548928916400770463731362260200138779253015723990883368474046806294290102566627854900909655538983741423097738569375424733 : Int) * 1285014358728 + (1 : Int) * 364217352490579435519325569435760615176786069316066284550020268166916922198915290335651530919389604354049802640196437441687128756355418120821921546240) * (121405784163526478506441856478586871725595356438688761516673422722305640732971763445217176973129868118016600880065479147229042918785139373607307182080 : Int) = (18927621384125399163248354133043420029109880511518685741411821806187429436457138966233621278801497585605076307184078379702809987813996141622769530271 : Int) * 364217352490579435519325569435760615176786069316066284550020268166916922198915290335651530919389604354049802640196437441687128756355418120821921546240 * 1285014358728 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))))) + ((q11EdgeS001G031082P05LogUp - q11EdgeS001G031082P05LogDown) / q11EdgeS001G031082P05LogDown)) = N3.frac (18927621384125399163248354133043420029109880511518685741411821806187429436457138966233621278801497585605076307184078379702809987813996141622769530271) (121405784163526478506441856478586871725595356438688761516673422722305640732971763445217176973129868118016600880065479147229042918785139373607307182080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G031082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (121405784163526478506441856478586871725595356438688761516673422722305640732971763445217176973129868118016600880065479147229042918785139373607307182080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11578157821991584635395227096422850773391280788296581412951795837622226784989525169870107362092005550195369804388568796847252170446886002884608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18927621384125399163248354133043420029109880511518685741411821806187429436457138966233621278801497585605076307184078379702809987813996141622769530271 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 121405784163526478506441856478586871725595356438688761516673422722305640732971763445217176973129868118016600880065479147229042918785139373607307182080) * (11578157821991584635395227096422850773391280788296581412951795837622226784989525169870107362092005550195369804388568796847252170446886002884608000000000000000000000 : Int) = (9830446088861754987134923658606162298474951689517193902560434804988328748789615031099663770892776040821824939310772169704656765963027738458708538259343801240497519 : Int) * 121405784163526478506441856478586871725595356438688761516673422722305640732971763445217176973129868118016600880065479147229042918785139373607307182080 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))))) + ((q11EdgeS001G031082P05LogUp - q11EdgeS001G031082P05LogDown) / q11EdgeS001G031082P05LogDown)) + ((q11EdgeS001G031082P05LogK : Rat) * L2.hi)) = N3.frac (9830446088861754987134923658606162298474951689517193902560434804988328748789615031099663770892776040821824939310772169704656765963027738458708538259343801240497519) (11578157821991584635395227096422850773391280788296581412951795837622226784989525169870107362092005550195369804388568796847252170446886002884608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3859385940663861545131742365474283591130426929432193804317265279207408928329841723290035787364001850065123268129522932282417390148962000961536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933541410222 : Int) * 3859385940663861545131742365474283591130426929432193804317265279207408928329841723290035787364001850065123268129522932282417390148962000961536000000000000000000000 ≤ (3276815362950855582876774515370027561966576671351207949404568899221386316352791570855459460242735371593702455955739101229463847285846749392567509073559815658631387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1198142906296953578167708080802216788618956024137659700689862300716178026703561491229909352591840390603378646962498046126081963977003718218410637724289864734605312 rfl
  have hInt114 : (3276815362950855582876774515370027561966576671351207949404568899221386316352791570855459460242735371593702455955739101229463847285846749392567509073559815658631387 : Int) * 1099511627776 < ((933541410222 : Int)+1) * 3859385940663861545131742365474283591130426929432193804317265279207408928329841723290035787364001850065123268129522932282417390148962000961536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2661243034366907966964034284672066802511470905294534103627402978491230901626280232060126434772161459461744621167024886156335426171958282743125362275710135265394687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))))) + ((q11EdgeS001G031082P05LogK : Rat) * L2.lo))) = N3.frac (933541410222) 1099511627776 := root129_rdn_cert (933541410222 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11578157821991584635395227096422850773391280788296581412951795837622226784989525169870107362092005550195369804388568796847252170446886002884608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933541410224 : Int)-1) * 11578157821991584635395227096422850773391280788296581412951795837622226784989525169870107362092005550195369804388568796847252170446886002884608000000000000000000000 < (9830446088861754987134923658606162298474951689517193902560434804988328748789615031099663770892776040821824939310772169704656765963027738458708538259343801240497519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2118845971486265853625110387053223225453497127096203272807355274842277245094519480825160599688823454603350974008286389896977694358024003733092543554835167779487743 rfl
  have hInt118 : (9830446088861754987134923658606162298474951689517193902560434804988328748789615031099663770892776040821824939310772169704656765963027738458708538259343801240497519 : Int) * 1099511627776 ≤ (933541410224 : Int) * 11578157821991584635395227096422850773391280788296581412951795837622226784989525169870107362092005550195369804388568796847252170446886002884608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9459311850505318781770116709369627547937783661200378140144440562779949539895005689044946762403182095592018830380282406950274476088861999151515456445164832220512256 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))))) + ((q11EdgeS001G031082P05LogUp - q11EdgeS001G031082P05LogDown) / q11EdgeS001G031082P05LogDown)) + ((q11EdgeS001G031082P05LogK : Rat) * L2.hi))) = N3.frac (933541410224) 1099511627776 := root129_rup_cert (933541410224 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G031082P05LogPositive.lo = N3.frac (466770705111) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G031082P05LogPositive.hi = N3.frac (58346338139) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933541410222 : Int) * 549755813888 = (466770705111 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))))) + ((q11EdgeS001G031082P05LogK : Rat) * L2.lo))) = q11EdgeS001G031082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933541410224 : Int) * 68719476736 = (58346338139 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P05LogY * q11EdgeS001G031082P05LogP6) / ((1 : Rat) - (q11EdgeS001G031082P05LogY ^ 2))))) + ((q11EdgeS001G031082P05LogUp - q11EdgeS001G031082P05LogDown) / q11EdgeS001G031082P05LogDown)) + ((q11EdgeS001G031082P05LogK : Rat) * L2.hi))) = q11EdgeS001G031082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G031082P05LogValue : QI := ⟨((466770705111 : Rat) / 549755813888), ((58346338139 : Rat) / 68719476736)⟩
theorem q11EdgeS001G031082P05LogValue_exact : logI q11EdgeS001G031082P05LogArgument = q11EdgeS001G031082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082P05LogArgument q11EdgeS001G031082P05LogK q11EdgeS001G031082P05LogPositive q11EdgeS001G031082P05LogValue q11EdgeS001G031082P05LogK_exact q11EdgeS001G031082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P05LogArgument = N3.frac (23515361466939225316304908784603972007289) (10060359710623457372769863871145506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10060359710623457372769863871145506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10060359710623457372769863871145506249999 rfl
  have hInt7 : (0 : Int) * 10060359710623457372769863871145506250000 < (23515361466939225316304908784603972007289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23515361466939225316304908784603972007288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P05LogPositive.lo = N3.frac (466770705111) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G031082P05LogPositive.hi = N3.frac (58346338139) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G031082P05LogValue.lo = N3.frac (466770705111) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G031082P05LogValue.hi = N3.frac (58346338139) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (466770705111 : Int) * 549755813888 = (466770705111 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G031082P05LogPositive.lo = q11EdgeS001G031082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58346338139 : Int) * 68719476736 = (58346338139 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G031082P05LogPositive.hi = q11EdgeS001G031082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082P05AtanMagnitude : Rat := ((152831061607787110517 : Rat) / 12570921795000000000)
def q11EdgeS001G031082P05AtanReduced : Rat := ((12570921795000000000 : Rat) / 152831061607787110517)
def q11EdgeS001G031082P05AtanRatio : Rat := ((12570921795000000000 : Rat) / 152831061607787110517)
def q11EdgeS001G031082P05AtanDown : Rat := ((90438910389 : Rat) / 1099511627776)
def q11EdgeS001G031082P05AtanUp : Rat := ((45219455195 : Rat) / 549755813888)
def q11EdgeS001G031082P05AtanIndex : Nat := 0
theorem q11EdgeS001G031082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082P05AtanArgument = q11EdgeS001G031082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082P05AtanArgument = N3.frac (152831061607787110517) (12570921795000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12570921795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12570921794999999999 rfl
  have hInt5 : (0 : Int) * 12570921795000000000 ≤ (152831061607787110517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152831061607787110517 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082P05AtanMagnitude = N3.frac (152831061607787110517) (12570921795000000000) := rfl
  have hInt8 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (152831061607787110517 : Int) * 12570921795000000000 = (152831061607787110517 : Int) * 12570921795000000000 := rfl
  have hBridge11 : q11EdgeS001G031082P05AtanArgument = q11EdgeS001G031082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082P05AtanMagnitude = q11EdgeS001G031082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G031082P05AtanMagnitude = N3.frac (152831061607787110517) (12570921795000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12570921795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12570921794999999999 rfl
  have hInt5 : (1 : Int) * 12570921795000000000 < (152831061607787110517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140260139812787110516 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12570921795000000000 * (152831061607787110517 : Int) = (12570921795000000000 : Int) * 1 * (152831061607787110517 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082P05AtanMagnitude) = N3.frac (12570921795000000000) (152831061607787110517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082P05AtanReduced = N3.frac (12570921795000000000) (152831061607787110517) := rfl
  have hInt14 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12570921795000000000 : Int) * 152831061607787110517 = (12570921795000000000 : Int) * 152831061607787110517 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082P05AtanMagnitude) = q11EdgeS001G031082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082P05AtanIndex_exact : atIdx q11EdgeS001G031082P05AtanReduced = q11EdgeS001G031082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G031082P05AtanReduced = N3.frac (12570921795000000000) (152831061607787110517) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (152831061607787110517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152831061607787110516 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12570921795000000000 : Int) * 8 < (1 : Int) * 152831061607787110517 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52263687247787110516 rfl
  have hBridge13 : q11EdgeS001G031082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082P05AtanIndex]
theorem q11EdgeS001G031082P05AtanRatio_exact : (q11EdgeS001G031082P05AtanReduced - (q11EdgeS001G031082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082P05AtanReduced * ((q11EdgeS001G031082P05AtanIndex : Rat) / 4)) = q11EdgeS001G031082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G031082P05AtanReduced = N3.frac (12570921795000000000) (152831061607787110517) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12570921795000000000 : Int) * 1 - (0 : Int) * 152831061607787110517) * (152831061607787110517 : Int) = (12570921795000000000 : Int) * 152831061607787110517 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082P05AtanReduced - ((q11EdgeS001G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (12570921795000000000) (152831061607787110517) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12570921795000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 152831061607787110517 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082P05AtanReduced * ((q11EdgeS001G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082P05AtanReduced * ((q11EdgeS001G031082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12570921795000000000 : Int) * 1 * (152831061607787110517 : Int) = (12570921795000000000 : Int) * 152831061607787110517 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P05AtanReduced - ((q11EdgeS001G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P05AtanReduced * ((q11EdgeS001G031082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12570921795000000000) (152831061607787110517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082P05AtanRatio = N3.frac (12570921795000000000) (152831061607787110517) := rfl
  have hInt35 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (152831061607787110517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12570921795000000000 : Int) * 152831061607787110517 = (12570921795000000000 : Int) * 152831061607787110517 := rfl
  have hBridge38 : ((q11EdgeS001G031082P05AtanReduced - ((q11EdgeS001G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P05AtanReduced * ((q11EdgeS001G031082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082P05AtanDown_exact : rdn q11EdgeS001G031082P05AtanRatio = q11EdgeS001G031082P05AtanDown := by
  have hBridge1 : q11EdgeS001G031082P05AtanRatio = N3.frac (12570921795000000000) (152831061607787110517) := rfl
  have hInt2 : 0 < (152831061607787110517 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90438910389 : Int) * 152831061607787110517 ≤ (12570921795000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62849025283797538887 rfl
  have hInt4 : (12570921795000000000 : Int) * 1099511627776 < ((90438910389 : Int)+1) * 152831061607787110517 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89982036323989571629 rfl
  have hBridge5 : (rdn q11EdgeS001G031082P05AtanRatio) = N3.frac (90438910389) 1099511627776 := root129_rdn_cert (90438910389 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90438910389 : Int) * 1099511627776 = (90438910389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082P05AtanRatio) = q11EdgeS001G031082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082P05AtanUp_exact : rup q11EdgeS001G031082P05AtanRatio = q11EdgeS001G031082P05AtanUp := by
  have hBridge1 : q11EdgeS001G031082P05AtanRatio = N3.frac (12570921795000000000) (152831061607787110517) := rfl
  have hInt2 : 0 < (152831061607787110517 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90438910390 : Int)-1) * 152831061607787110517 < (12570921795000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62849025283797538886 rfl
  have hInt4 : (12570921795000000000 : Int) * 1099511627776 ≤ (90438910390 : Int) * 152831061607787110517 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89982036323989571630 rfl
  have hBridge5 : (rup q11EdgeS001G031082P05AtanRatio) = N3.frac (90438910390) 1099511627776 := root129_rup_cert (90438910390 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P05AtanUp = N3.frac (45219455195) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90438910390 : Int) * 549755813888 = (45219455195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082P05AtanRatio) = q11EdgeS001G031082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082P05AtanH0 : Rat := ((991933193027676844708260326823643519463781224130254610060477234280957001558779860055994724346738398254926149230851665904597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G031082P05AtanH1 : Rat := ((819032786073079728342431108696307739021216099244196027910490983305672411488611840598249980145041609 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G031082P05AtanH2 : Rat := ((135393199542054003639903107445247104226825068955585960682545047630611535077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G031082P05AtanH3 : Rat := ((15992388614067260868548604531591092926689858645335 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G031082P05AtanH4 : Rat := ((13224571247149774772586047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G031082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P05AtanP1 : Rat := ((8179196512349572131321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G031082P05AtanP2 : Rat := ((66899255587631404458508458979700306469205041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G031082P05AtanP3 : Rat := ((547182157981137409048250264751973209396494043966293882434927189161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G031082P05AtanP4 : Rat := ((4475510398179231691066456139759176454588399505686910615873074165327836709038462499811681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G031082P05AtanP5 : Rat := ((36606079039771816707051430998523608685587945193475090658410016251889524616262906351371339772680774888301760601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G031082P05AtanP6 : Rat := ((299408314012894417555456409319525101934530691088275792049419013537302199704942971217659627516800173811306224038623685875488275883921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G031082P05AtanH6_exact : hsum (-q11EdgeS001G031082P05AtanDown ^ 2) 6 0 = q11EdgeS001G031082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge8 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (-8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082P05AtanH5_exact : hsum (-q11EdgeS001G031082P05AtanDown ^ 2) 5 1 = q11EdgeS001G031082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge8 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (-8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8179196512349572131321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH6)) = q11EdgeS001G031082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P05AtanDown ^ 2) 5 0 q11EdgeS001G031082P05AtanH6 q11EdgeS001G031082P05AtanH5 q11EdgeS001G031082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e7b271d39252f399 : q11EdgeS001G031082P05AtanH4 = N3.frac (13224571247149774772586047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanH4_exact : hsum (-q11EdgeS001G031082P05AtanDown ^ 2) 4 2 = q11EdgeS001G031082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge8 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (-8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P05AtanH4 = N3.frac (13224571247149774772586047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7b271d39252f399
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8179196512349572131321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8179196512349572131321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH5) = N3.frac (-8179196512349572131321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8179196512349572131321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13224571247149774772586047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH5)) = N3.frac (13224571247149774772586047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13224571247149774772586047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13224571247149774772586047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH5)) = q11EdgeS001G031082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P05AtanDown ^ 2) 4 1 q11EdgeS001G031082P05AtanH5 q11EdgeS001G031082P05AtanH4 q11EdgeS001G031082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c490c7f8bb1b995f : q11EdgeS001G031082P05AtanH3 = N3.frac (15992388614067260868548604531591092926689858645335) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanH3_exact : hsum (-q11EdgeS001G031082P05AtanDown ^ 2) 3 3 = q11EdgeS001G031082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge8 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (-8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P05AtanH3 = N3.frac (15992388614067260868548604531591092926689858645335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c490c7f8bb1b995f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P05AtanH4 = N3.frac (13224571247149774772586047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7b271d39252f399
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8179196512349572131321 : Int) * (13224571247149774772586047 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12018485224667318813132661184002898503628475343 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH4) = N3.frac (-12018485224667318813132661184002898503628475343) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12018485224667318813132661184002898503628475343 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15992388614067260868548604531591092926689858645335 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH4)) = N3.frac (15992388614067260868548604531591092926689858645335) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15992388614067260868548604531591092926689858645335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15992388614067260868548604531591092926689858645335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH4)) = q11EdgeS001G031082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P05AtanDown ^ 2) 3 2 q11EdgeS001G031082P05AtanH4 q11EdgeS001G031082P05AtanH3 q11EdgeS001G031082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f8e0a2f955f5d828 : q11EdgeS001G031082P05AtanH2 = N3.frac (135393199542054003639903107445247104226825068955585960682545047630611535077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanH2_exact : hsum (-q11EdgeS001G031082P05AtanDown ^ 2) 2 4 = q11EdgeS001G031082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge8 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (-8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P05AtanH2 = N3.frac (135393199542054003639903107445247104226825068955585960682545047630611535077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8e0a2f955f5d828
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P05AtanH3 = N3.frac (15992388614067260868548604531591092926689858645335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c490c7f8bb1b995f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8179196512349572131321 : Int) * (15992388614067260868548604531591092926689858645335 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-130804889176317947602160022391524298378238220767339818563725973784037535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH3) = N3.frac (-130804889176317947602160022391524298378238220767339818563725973784037535) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-130804889176317947602160022391524298378238220767339818563725973784037535 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135393199542054003639903107445247104226825068955585960682545047630611535077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH3)) = N3.frac (135393199542054003639903107445247104226825068955585960682545047630611535077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135393199542054003639903107445247104226825068955585960682545047630611535077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135393199542054003639903107445247104226825068955585960682545047630611535077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH3)) = q11EdgeS001G031082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P05AtanDown ^ 2) 2 3 q11EdgeS001G031082P05AtanH3 q11EdgeS001G031082P05AtanH2 q11EdgeS001G031082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c767787c62797039 : q11EdgeS001G031082P05AtanH1 = N3.frac (819032786073079728342431108696307739021216099244196027910490983305672411488611840598249980145041609) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanH1_exact : hsum (-q11EdgeS001G031082P05AtanDown ^ 2) 1 5 = q11EdgeS001G031082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge8 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (-8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P05AtanH1 = N3.frac (819032786073079728342431108696307739021216099244196027910490983305672411488611840598249980145041609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c767787c62797039
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P05AtanH2 = N3.frac (135393199542054003639903107445247104226825068955585960682545047630611535077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8e0a2f955f5d828
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8179196512349572131321 : Int) * (135393199542054003639903107445247104226825068955585960682545047630611535077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1107407585490217793217416059656608366941713954371762839706678568627394312311590386863474441846717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH2) = N3.frac (-1107407585490217793217416059656608366941713954371762839706678568627394312311590386863474441846717) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1107407585490217793217416059656608366941713954371762839706678568627394312311590386863474441846717 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819032786073079728342431108696307739021216099244196027910490983305672411488611840598249980145041609 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH2)) = N3.frac (819032786073079728342431108696307739021216099244196027910490983305672411488611840598249980145041609) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819032786073079728342431108696307739021216099244196027910490983305672411488611840598249980145041609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819032786073079728342431108696307739021216099244196027910490983305672411488611840598249980145041609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH2)) = q11EdgeS001G031082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P05AtanDown ^ 2) 1 4 q11EdgeS001G031082P05AtanH2 q11EdgeS001G031082P05AtanH1 q11EdgeS001G031082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0886ad8a5eb79a04 : q11EdgeS001G031082P05AtanH0 = N3.frac (991933193027676844708260326823643519463781224130254610060477234280957001558779860055994724346738398254926149230851665904597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanH0_exact : hsum (-q11EdgeS001G031082P05AtanDown ^ 2) 0 6 = q11EdgeS001G031082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge8 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (-8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P05AtanH0 = N3.frac (991933193027676844708260326823643519463781224130254610060477234280957001558779860055994724346738398254926149230851665904597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0886ad8a5eb79a04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P05AtanH1 = N3.frac (819032786073079728342431108696307739021216099244196027910490983305672411488611840598249980145041609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c767787c62797039
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8179196512349572131321 : Int) * (819032786073079728342431108696307739021216099244196027910490983305672411488611840598249980145041609 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2233010035782962309268554397516052153155506108996442379326617987192332917703999876418736666114666847896571978656119045163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH1) = N3.frac (-2233010035782962309268554397516052153155506108996442379326617987192332917703999876418736666114666847896571978656119045163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2233010035782962309268554397516052153155506108996442379326617987192332917703999876418736666114666847896571978656119045163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991933193027676844708260326823643519463781224130254610060477234280957001558779860055994724346738398254926149230851665904597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH1)) = N3.frac (991933193027676844708260326823643519463781224130254610060477234280957001558779860055994724346738398254926149230851665904597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991933193027676844708260326823643519463781224130254610060477234280957001558779860055994724346738398254926149230851665904597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991933193027676844708260326823643519463781224130254610060477234280957001558779860055994724346738398254926149230851665904597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P05AtanDown ^ 2)) * q11EdgeS001G031082P05AtanH1)) = q11EdgeS001G031082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P05AtanDown ^ 2) 0 5 q11EdgeS001G031082P05AtanH1 q11EdgeS001G031082P05AtanH0 q11EdgeS001G031082P05AtanH1_exact hBridge33
theorem q11EdgeS001G031082P05AtanP0_exact : (q11EdgeS001G031082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee070423f510e25e : q11EdgeS001G031082P05AtanP1 = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanP1_exact : (q11EdgeS001G031082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G031082P05AtanP1 = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee070423f510e25e
  have hBridge2 : q11EdgeS001G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge10 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8179196512349572131321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P05AtanP0 * (q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8179196512349572131321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8179196512349572131321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P05AtanP0 * (q11EdgeS001G031082P05AtanDown ^ 2)) = q11EdgeS001G031082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05AtanDown ^ 2) 0 q11EdgeS001G031082P05AtanP0 q11EdgeS001G031082P05AtanP1 q11EdgeS001G031082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06cc23285dc35056 : q11EdgeS001G031082P05AtanP2 = N3.frac (66899255587631404458508458979700306469205041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanP2_exact : (q11EdgeS001G031082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G031082P05AtanP2 = N3.frac (66899255587631404458508458979700306469205041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06cc23285dc35056
  have hBridge2 : q11EdgeS001G031082P05AtanP1 = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee070423f510e25e
  have hBridge3 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge10 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8179196512349572131321 : Int) * (8179196512349572131321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (66899255587631404458508458979700306469205041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P05AtanP1 * (q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (66899255587631404458508458979700306469205041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66899255587631404458508458979700306469205041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (66899255587631404458508458979700306469205041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P05AtanP1 * (q11EdgeS001G031082P05AtanDown ^ 2)) = q11EdgeS001G031082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05AtanDown ^ 2) 1 q11EdgeS001G031082P05AtanP1 q11EdgeS001G031082P05AtanP2 q11EdgeS001G031082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7b280a98f44d1c53 : q11EdgeS001G031082P05AtanP3 = N3.frac (547182157981137409048250264751973209396494043966293882434927189161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanP3_exact : (q11EdgeS001G031082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G031082P05AtanP3 = N3.frac (547182157981137409048250264751973209396494043966293882434927189161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b280a98f44d1c53
  have hBridge2 : q11EdgeS001G031082P05AtanP2 = N3.frac (66899255587631404458508458979700306469205041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06cc23285dc35056
  have hBridge3 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge10 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66899255587631404458508458979700306469205041 : Int) * (8179196512349572131321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (547182157981137409048250264751973209396494043966293882434927189161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P05AtanP2 * (q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (547182157981137409048250264751973209396494043966293882434927189161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (547182157981137409048250264751973209396494043966293882434927189161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (547182157981137409048250264751973209396494043966293882434927189161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P05AtanP2 * (q11EdgeS001G031082P05AtanDown ^ 2)) = q11EdgeS001G031082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05AtanDown ^ 2) 2 q11EdgeS001G031082P05AtanP2 q11EdgeS001G031082P05AtanP3 q11EdgeS001G031082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5668bca868486ab : q11EdgeS001G031082P05AtanP4 = N3.frac (4475510398179231691066456139759176454588399505686910615873074165327836709038462499811681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanP4_exact : (q11EdgeS001G031082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G031082P05AtanP4 = N3.frac (4475510398179231691066456139759176454588399505686910615873074165327836709038462499811681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5668bca868486ab
  have hBridge2 : q11EdgeS001G031082P05AtanP3 = N3.frac (547182157981137409048250264751973209396494043966293882434927189161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b280a98f44d1c53
  have hBridge3 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge10 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (547182157981137409048250264751973209396494043966293882434927189161 : Int) * (8179196512349572131321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4475510398179231691066456139759176454588399505686910615873074165327836709038462499811681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P05AtanP3 * (q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (4475510398179231691066456139759176454588399505686910615873074165327836709038462499811681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4475510398179231691066456139759176454588399505686910615873074165327836709038462499811681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4475510398179231691066456139759176454588399505686910615873074165327836709038462499811681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P05AtanP3 * (q11EdgeS001G031082P05AtanDown ^ 2)) = q11EdgeS001G031082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05AtanDown ^ 2) 3 q11EdgeS001G031082P05AtanP3 q11EdgeS001G031082P05AtanP4 q11EdgeS001G031082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a4568211e4b7cb3c : q11EdgeS001G031082P05AtanP5 = N3.frac (36606079039771816707051430998523608685587945193475090658410016251889524616262906351371339772680774888301760601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanP5_exact : (q11EdgeS001G031082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G031082P05AtanP5 = N3.frac (36606079039771816707051430998523608685587945193475090658410016251889524616262906351371339772680774888301760601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4568211e4b7cb3c
  have hBridge2 : q11EdgeS001G031082P05AtanP4 = N3.frac (4475510398179231691066456139759176454588399505686910615873074165327836709038462499811681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5668bca868486ab
  have hBridge3 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge10 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4475510398179231691066456139759176454588399505686910615873074165327836709038462499811681 : Int) * (8179196512349572131321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (36606079039771816707051430998523608685587945193475090658410016251889524616262906351371339772680774888301760601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P05AtanP4 * (q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (36606079039771816707051430998523608685587945193475090658410016251889524616262906351371339772680774888301760601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36606079039771816707051430998523608685587945193475090658410016251889524616262906351371339772680774888301760601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (36606079039771816707051430998523608685587945193475090658410016251889524616262906351371339772680774888301760601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P05AtanP4 * (q11EdgeS001G031082P05AtanDown ^ 2)) = q11EdgeS001G031082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05AtanDown ^ 2) 4 q11EdgeS001G031082P05AtanP4 q11EdgeS001G031082P05AtanP5 q11EdgeS001G031082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ae1ffaeb79eea263 : q11EdgeS001G031082P05AtanP6 = N3.frac (299408314012894417555456409319525101934530691088275792049419013537302199704942971217659627516800173811306224038623685875488275883921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanP6_exact : (q11EdgeS001G031082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G031082P05AtanP6 = N3.frac (299408314012894417555456409319525101934530691088275792049419013537302199704942971217659627516800173811306224038623685875488275883921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ae1ffaeb79eea263
  have hBridge2 : q11EdgeS001G031082P05AtanP5 = N3.frac (36606079039771816707051430998523608685587945193475090658410016251889524616262906351371339772680774888301760601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4568211e4b7cb3c
  have hBridge3 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90438910389 : Int) * (90438910389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8179196512349572131321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P05AtanDown ^ 2) = (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanDown) := pow_two q11EdgeS001G031082P05AtanDown
  have hBridge10 : (q11EdgeS001G031082P05AtanDown ^ 2) = N3.frac (8179196512349572131321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36606079039771816707051430998523608685587945193475090658410016251889524616262906351371339772680774888301760601 : Int) * (8179196512349572131321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (299408314012894417555456409319525101934530691088275792049419013537302199704942971217659627516800173811306224038623685875488275883921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P05AtanP5 * (q11EdgeS001G031082P05AtanDown ^ 2)) = N3.frac (299408314012894417555456409319525101934530691088275792049419013537302199704942971217659627516800173811306224038623685875488275883921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299408314012894417555456409319525101934530691088275792049419013537302199704942971217659627516800173811306224038623685875488275883921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (299408314012894417555456409319525101934530691088275792049419013537302199704942971217659627516800173811306224038623685875488275883921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P05AtanP5 * (q11EdgeS001G031082P05AtanDown ^ 2)) = q11EdgeS001G031082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P05AtanDown ^ 2) 5 q11EdgeS001G031082P05AtanP5 q11EdgeS001G031082P05AtanP6 q11EdgeS001G031082P05AtanP5_exact hBridge19
def q11EdgeS001G031082P05AtanSeries : QI := ⟨((1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Rat) / (5005 * 2 ^ 520)), ((1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G031082P05AtanShifted : QI := ⟨((1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Rat) / (5005 * 2 ^ 520)), ((1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G031082P05AtanPositive : QI := ⟨((487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423 : Rat) / (95462799072265625 * 2 ^ 520)), ((487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G031082P05AtanValue : QI := ⟨((1636873051837 : Rat) / 1099511627776), ((1636873051839 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_53f7c2188d3fc600 : q11EdgeS001G031082P05AtanSeries.lo = N3.frac (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d198f6fa16a8814 : q11EdgeS001G031082P05AtanSeries.hi = N3.frac (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanSeries_exact : atser q11EdgeS001G031082P05AtanRatio = q11EdgeS001G031082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082P05AtanRatio q11EdgeS001G031082P05AtanDown q11EdgeS001G031082P05AtanUp q11EdgeS001G031082P05AtanH0 q11EdgeS001G031082P05AtanP6 q11EdgeS001G031082P05AtanSeries
    q11EdgeS001G031082P05AtanDown_exact q11EdgeS001G031082P05AtanUp_exact q11EdgeS001G031082P05AtanH0_exact q11EdgeS001G031082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P05AtanDown = N3.frac (90438910389) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082P05AtanUp = N3.frac (45219455195) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G031082P05AtanH0 = N3.frac (991933193027676844708260326823643519463781224130254610060477234280957001558779860055994724346738398254926149230851665904597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0886ad8a5eb79a04
  have hBridge7 : q11EdgeS001G031082P05AtanP6 = N3.frac (299408314012894417555456409319525101934530691088275792049419013537302199704942971217659627516800173811306224038623685875488275883921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ae1ffaeb79eea263
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (90438910389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90438910389 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (90438910389 : Int) * (991933193027676844708260326823643519463781224130254610060477234280957001558779860055994724346738398254926149230851665904597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (89709357156104705755420624545687349263265487460216821143013638461710029113136625079782067397451430564202659988101835086897214706158233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanH0) = N3.frac (89709357156104705755420624545687349263265487460216821143013638461710029113136625079782067397451430564202659988101835086897214706158233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (90438910389 : Int) * (299408314012894417555456409319525101934530691088275792049419013537302199704942971217659627516800173811306224038623685875488275883921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (27078161680733731219816270640444235161893111716102815245675404824812851547927919614309325267295009511340348190867045201786169194286041084955269 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanP6) = N3.frac (27078161680733731219816270640444235161893111716102815245675404824812851547927919614309325267295009511340348190867045201786169194286041084955269) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27078161680733731219816270640444235161893111716102815245675404824812851547927919614309325267295009511340348190867045201786169194286041084955269 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (27078161680733731219816270640444235161893111716102815245675404824812851547927919614309325267295009511340348190867045201786169194286041084955269 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanP6) / (13 : Rat)) = N3.frac (27078161680733731219816270640444235161893111716102815245675404824812851547927919614309325267295009511340348190867045201786169194286041084955269) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((89709357156104705755420624545687349263265487460216821143013638461710029113136625079782067397451430564202659988101835086897214706158233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (27078161680733731219816270640444235161893111716102815245675404824812851547927919614309325267295009511340348190867045201786169194286041084955269 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanH0) - ((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanP6) / (13 : Rat))) = N3.frac (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((89709357156104705755420624545687349263265487460216821143013638461710029113136625079782067397451430564202659988101835086897214706158233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (27078161680733731219816270640444235161893111716102815245675404824812851547927919614309325267295009511340348190867045201786169194286041084955269 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1409875455651600370388500532941021265724674283668510284778946816320924317907595993366550695690877280767407323174230554119396811271719620222599945533349706289669 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanH0) + ((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanP6) / (13 : Rat))) = N3.frac (1409875455651600370388500532941021265724674283668510284778946816320924317907595993366550695690877280767407323174230554119396811271719620222599945533349706289669) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45219455195 : Int) * 1099511627776 - (90438910389 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G031082P05AtanUp - q11EdgeS001G031082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1409875455651600370388500532941021265724674283668510284778946816320924317907595993366550695690877280767407323174230554119396811271719620222599945533349706289669 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanH0) + ((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P05AtanUp - q11EdgeS001G031082P05AtanDown)) = N3.frac (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082P05AtanSeries.lo = N3.frac (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f7c2188d3fc600
  have hBridge52 : q11EdgeS001G031082P05AtanSeries.hi = N3.frac (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d198f6fa16a8814
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanH0) - ((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanP6) / (13 : Rat))) = q11EdgeS001G031082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanH0) + ((q11EdgeS001G031082P05AtanDown * q11EdgeS001G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P05AtanUp - q11EdgeS001G031082P05AtanDown)) = q11EdgeS001G031082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7e45439bdbe7428f : q11EdgeS001G031082P05AtanShifted.lo = N3.frac (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1324ce427e9c5086 : q11EdgeS001G031082P05AtanShifted.hi = N3.frac (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanShifted_exact : atanS q11EdgeS001G031082P05AtanReduced = q11EdgeS001G031082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082P05AtanReduced q11EdgeS001G031082P05AtanRatio q11EdgeS001G031082P05AtanIndex q11EdgeS001G031082P05AtanSeries q11EdgeS001G031082P05AtanShifted
    q11EdgeS001G031082P05AtanIndex_exact q11EdgeS001G031082P05AtanRatio_exact q11EdgeS001G031082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P05AtanSeries.lo = N3.frac (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f7c2188d3fc600
  have hBridge5 : q11EdgeS001G031082P05AtanSeries.hi = N3.frac (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d198f6fa16a8814
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082P05AtanSeries.lo) = N3.frac (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082P05AtanSeries.hi) = N3.frac (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082P05AtanShifted.lo = N3.frac (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e45439bdbe7428f
  have hBridge17 : q11EdgeS001G031082P05AtanShifted.hi = N3.frac (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1324ce427e9c5086
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082P05AtanSeries.lo) = q11EdgeS001G031082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082P05AtanSeries.hi) = q11EdgeS001G031082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c02f0ee3ba842e1b : q11EdgeS001G031082P05AtanPositive.lo = N3.frac (487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_270bba206664cb9f : q11EdgeS001G031082P05AtanPositive.hi = N3.frac (487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P05AtanPositive_exact : atanP q11EdgeS001G031082P05AtanMagnitude = q11EdgeS001G031082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082P05AtanMagnitude q11EdgeS001G031082P05AtanReduced q11EdgeS001G031082P05AtanShifted q11EdgeS001G031082P05AtanPositive
    q11EdgeS001G031082P05AtanReduced_exact q11EdgeS001G031082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P05AtanMagnitude = N3.frac (152831061607787110517) (12570921795000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12570921795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12570921794999999999 rfl
  have hInt7 : (1 : Int) * 12570921795000000000 < (152831061607787110517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140260139812787110516 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082P05AtanShifted.lo = N3.frac (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e45439bdbe7428f
  have hBridge24 : q11EdgeS001G031082P05AtanShifted.hi = N3.frac (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1324ce427e9c5086
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1409875455667224721882832074059086159859789081028782018482984996930974398490520978919343622619579412813240100489885487909659451419311337340874783401307688620549 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P05AtanShifted.hi) = N3.frac (487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1409875455651579520204006367967982007196281141607435627082925417153185147845880887470858791192774262586951506016906822051289843646914244872320345281714290732539 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P05AtanShifted.lo) = N3.frac (487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082P05AtanPositive.lo = N3.frac (487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c02f0ee3ba842e1b
  have hBridge46 : q11EdgeS001G031082P05AtanPositive.hi = N3.frac (487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_270bba206664cb9f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P05AtanShifted.hi) = q11EdgeS001G031082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P05AtanShifted.lo) = q11EdgeS001G031082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082P05AtanValue_exact : atanI q11EdgeS001G031082P05AtanArgument = q11EdgeS001G031082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082P05AtanArgument q11EdgeS001G031082P05AtanMagnitude q11EdgeS001G031082P05AtanPositive q11EdgeS001G031082P05AtanValue
    q11EdgeS001G031082P05AtanMagnitude_exact q11EdgeS001G031082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P05AtanArgument = N3.frac (152831061607787110517) (12570921795000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12570921795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12570921794999999999 rfl
  have hInt7 : (0 : Int) * 12570921795000000000 ≤ (152831061607787110517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152831061607787110517 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P05AtanPositive.lo = N3.frac (487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c02f0ee3ba842e1b
  have hBridge10 : q11EdgeS001G031082P05AtanPositive.hi = N3.frac (487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_270bba206664cb9f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1636873051837 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 262767892371387449285690440884708952727176257506495174873638309451421571062844361125198447871449467903967908158395647680234702005994376940888159660440713208901416527748661248 rfl
  have hInt13 : (487805937071094338716905099768732081699359189550094180758350218534155723707938911418031318025752928160361767854831014573957803589556457478561654403370141430149178890504937423 : Int) * 1099511627776 < ((1636873051837 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64898507479016351902629847767733722409709611302415610553639156495001421957263561818616888370373538226835848922773115427787945374248750903750025951255824391098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G031082P05AtanPositive.lo) = N3.frac (1636873051837) 1099511627776 := root129_rdn_cert (1636873051837 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1636873051839 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 263205154233875603236178543575415917801311799163188594115951089077623679930244817446119598978986137251123600902170613980854893679222608938685227320582660287319828135344603135 rfl
  have hInt17 : (487805937071392747258865272170417575296813622479511835254183489350402373632783430374817358150819081144570296792681110627606237806412135974059242122227713077673341803426701361 : Int) * 1099511627776 ≤ (1636873051839 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64461245616528197952141745077026757335574069645722191311326376868799313089863105497695737262836868879680156178998149127167753701020518905952958291113877312680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G031082P05AtanPositive.hi) = N3.frac (1636873051839) 1099511627776 := root129_rup_cert (1636873051839 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082P05AtanValue.lo = N3.frac (1636873051837) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082P05AtanValue.hi = N3.frac (1636873051839) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1636873051837 : Int) * 1099511627776 = (1636873051837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082P05AtanPositive.lo) = q11EdgeS001G031082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1636873051839 : Int) * 1099511627776 = (1636873051839 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082P05AtanPositive.hi) = q11EdgeS001G031082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082P05 : EV := ⟨⟨((-758967531115 : Rat) / 1099511627776), ((-94870941389 : Rat) / 137438953472)⟩, ⟨((466770705111 : Rat) / 1099511627776), ((58346338139 : Rat) / 137438953472)⟩, ⟨((1636873051837 : Rat) / 1099511627776), ((1636873051839 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082P05AtU_exact : edge q11EdgeS001G031082P05U q11EdgeS001G031082Y = q11EdgeS001G031082P05 := by
  refine q11Edge082_exact q11EdgeS001G031082P05U q11EdgeS001G031082Y q11EdgeS001G031082P05LogArgument q11EdgeS001G031082P05AtanArgument q11EdgeS001G031082P05LogValue q11EdgeS001G031082P05AtanValue q11EdgeS001G031082P05
    q11EdgeS001G031082P05LogArgument_exact q11EdgeS001G031082P05AtanArgument_exact q11EdgeS001G031082P05LogValue_exact q11EdgeS001G031082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P05U = N3.frac (152831061607787110517) (100301344510547102500) := rfl
  have hBridge5 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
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
  have hInt17 : 0 < (100301344510547102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100301344510547102499 rfl
  have hInt18 : (0 : Int) * 100301344510547102500 ≤ (152831061607787110517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152831061607787110517 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082P05LogValue.lo = N3.frac (466770705111) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G031082P05LogValue.hi = N3.frac (58346338139) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (466770705111 : Int) * (1099511627776 : Int) = (466770705111 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.lo) = N3.frac (466770705111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (58346338139 : Int) * (137438953472 : Int) = (58346338139 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.hi) = N3.frac (58346338139) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082P05AtanValue.lo = N3.frac (1636873051837) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082P05AtanValue.hi = N3.frac (1636873051839) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((466770705111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632740922665 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.lo) - (1 : Rat)) = N3.frac (-632740922665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22056498914182601334019063808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (152831061607787110517 : Int) * (-632740922665 : Int) * (22056498914182601334019063808000 : Int) = (-19340493386716534931484181033561 : Int) * 100301344510547102500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.lo) - (1 : Rat))) = N3.frac (-19340493386716534931484181033561) (22056498914182601334019063808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1636873051837 : Int) * (344632795534103145844047872 : Int) = (64303134759330962773171875 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082P05AtanValue.lo) = N3.frac (64303134759330962773171875) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22056498914182601334019063808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22056498914182601334019063808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-19340493386716534931484181033561 : Int) * 344632795534103145844047872 + (64303134759330962773171875 : Int) * 22056498914182601334019063808000) * (22056498914182601334019063808000 : Int) = (-15225092762119353314001181033561 : Int) * 22056498914182601334019063808000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P05AtanValue.lo)) = N3.frac (-15225092762119353314001181033561) (22056498914182601334019063808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((58346338139 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79092615333 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.hi) - (1 : Rat)) = N3.frac (-79092615333) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13785311821364125833761914880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (152831061607787110517 : Int) * (-79092615333 : Int) * (13785311821364125833761914880000 : Int) = (-12087808366678730449476639757161 : Int) * 100301344510547102500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.hi) - (1 : Rat))) = N3.frac (-12087808366678730449476639757161) (13785311821364125833761914880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1636873051839 : Int) * (344632795534103145844047872 : Int) = (64303134759409531034390625 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082P05AtanValue.hi) = N3.frac (64303134759409531034390625) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13785311821364125833761914880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13785311821364125833761914880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12087808366678730449476639757161 : Int) * 344632795534103145844047872 + (64303134759409531034390625 : Int) * 13785311821364125833761914880000) * (13785311821364125833761914880000 : Int) = (-9515682976302349208101014757161 : Int) * 13785311821364125833761914880000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P05AtanValue.hi)) = N3.frac (-9515682976302349208101014757161) (13785311821364125833761914880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22056498914182601334019063808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-758967531115 : Int) * 22056498914182601334019063808000 ≤ (-15225092762119353314001181033561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19401078898855708904297190129664 rfl
  have hInt80 : (-15225092762119353314001181033561 : Int) * 1099511627776 < ((-758967531115 : Int)+1) * 22056498914182601334019063808000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2655420015326892429721873678335 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P05AtanValue.lo))) = N3.frac (-758967531115) 1099511627776 := root129_rdn_cert (-758967531115 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13785311821364125833761914880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-758967531112 : Int)-1) * 13785311821364125833761914880000 < (-9515682976302349208101014757161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9015460505811896037369198936063 rfl
  have hInt84 : (-9515682976302349208101014757161 : Int) * 1099511627776 ≤ (-758967531112 : Int) * 13785311821364125833761914880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4769851315552229796392715943936 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P05AtanValue.hi))) = N3.frac (-758967531112) 1099511627776 := root129_rup_cert (-758967531112 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082P05.g.lo = N3.frac (-758967531115) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-758967531115 : Int) * 1099511627776 = (-758967531115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P05AtanValue.lo))) = q11EdgeS001G031082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082P05.g.hi = N3.frac (-94870941389) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-758967531112 : Int) * 137438953472 = (-94870941389 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P05AtanValue.hi))) = q11EdgeS001G031082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082P05.l.lo = N3.frac (466770705111) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (466770705111 : Int) * 1099511627776 = (466770705111 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.lo) = q11EdgeS001G031082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082P05.l.hi = N3.frac (58346338139) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (58346338139 : Int) * 137438953472 = (58346338139 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P05LogValue.hi) = q11EdgeS001G031082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082P05.a.lo = N3.frac (1636873051837) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1636873051837 : Int) * 1099511627776 = (1636873051837 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082P05AtanValue.lo = q11EdgeS001G031082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082P05.a.hi = N3.frac (1636873051839) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1636873051839 : Int) * 1099511627776 = (1636873051839 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082P05AtanValue.hi = q11EdgeS001G031082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082P05_exact : edge (q11EdgeS001G031082X - pinnedEdge 5) q11EdgeS001G031082Y = q11EdgeS001G031082P05 := by
  rw [q11EdgeS001G031082P05U_exact]
  exact q11EdgeS001G031082P05AtU_exact

end Li2Lean.P0.Q11Data
end
