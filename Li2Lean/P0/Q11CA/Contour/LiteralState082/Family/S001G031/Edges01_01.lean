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
def q11EdgeS001G031082P01U : Rat := ((202981733863060661767 : Rat) / 100301344510547102500)
def q11EdgeS001G031082P01LogArgument : Rat := ((41359612356830393386083710311691975562289 : Rat) / 10060359710623457372769863871145506250000)
def q11EdgeS001G031082P01AtanArgument : Rat := ((202981733863060661767 : Rat) / 12570921795000000000)
theorem q11EdgeS001G031082P01U_exact : q11EdgeS001G031082X - pinnedEdge 1 = q11EdgeS001G031082P01U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 32 - (12 : Int) * 200602689021094205000) * (100301344510547102500 : Int) = (202981733863060661767 : Int) * 200602689021094205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G031082X - pinnedEdge 1) = N3.frac (202981733863060661767) (100301344510547102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082P01U = N3.frac (202981733863060661767) (100301344510547102500) := rfl
  have hInt9 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (202981733863060661767 : Int) * 100301344510547102500 = (202981733863060661767 : Int) * 100301344510547102500 := rfl
  have hBridge12 : (q11EdgeS001G031082X - pinnedEdge 1) = q11EdgeS001G031082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082P01LogArgument_exact : q11EdgeS001G031082P01U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082P01LogArgument := by
  have hBridge1 : q11EdgeS001G031082P01U = N3.frac (202981733863060661767) (100301344510547102500) := rfl
  have hInt2 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202981733863060661767 : Int) * (202981733863060661767 : Int) * (10060359710623457372769863871145506250000 : Int) = (41201584282054387364058710311691975562289 : Int) * 100301344510547102500 * 100301344510547102500 := rfl
  have hBridge6 : (q11EdgeS001G031082P01U * q11EdgeS001G031082P01U) = N3.frac (41201584282054387364058710311691975562289) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01U ^ 2) = (q11EdgeS001G031082P01U * q11EdgeS001G031082P01U) := pow_two q11EdgeS001G031082P01U
  have hBridge8 : (q11EdgeS001G031082P01U ^ 2) = N3.frac (41201584282054387364058710311691975562289) (10060359710623457372769863871145506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((41201584282054387364058710311691975562289 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 10060359710623457372769863871145506250000) * (10060359710623457372769863871145506250000 : Int) = (41359612356830393386083710311691975562289 : Int) * 10060359710623457372769863871145506250000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082P01U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (41359612356830393386083710311691975562289) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082P01LogArgument = N3.frac (41359612356830393386083710311691975562289) (10060359710623457372769863871145506250000) := rfl
  have hInt23 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41359612356830393386083710311691975562289 : Int) * 10060359710623457372769863871145506250000 = (41359612356830393386083710311691975562289 : Int) * 10060359710623457372769863871145506250000 := rfl
  have hBridge26 : ((q11EdgeS001G031082P01U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082P01AtanArgument_exact : q11EdgeS001G031082P01U / q11EdgeS001G031082Y = q11EdgeS001G031082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G031082P01U = N3.frac (202981733863060661767) (100301344510547102500) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (202981733863060661767 : Int) * 40120537804218841 * (12570921795000000000 : Int) = (202981733863060661767 : Int) * 100301344510547102500 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082P01U / q11EdgeS001G031082Y) = N3.frac (202981733863060661767) (12570921795000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082P01AtanArgument = N3.frac (202981733863060661767) (12570921795000000000) := rfl
  have hInt10 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202981733863060661767 : Int) * 12570921795000000000 = (202981733863060661767 : Int) * 12570921795000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082P01U / q11EdgeS001G031082Y) = q11EdgeS001G031082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082P01LogK : Int := 2
def q11EdgeS001G031082P01LogDown : Rat := ((565031669029 : Rat) / 549755813888)
def q11EdgeS001G031082P01LogUp : Rat := ((1130063338059 : Rat) / 1099511627776)
def q11EdgeS001G031082P01LogY : Rat := ((15275855141 : Rat) / 1114787482917)
theorem q11EdgeS001G031082P01LogK_exact : logRed q11EdgeS001G031082P01LogArgument = q11EdgeS001G031082P01LogK := by
  have hBridge1 : q11EdgeS001G031082P01LogArgument = N3.frac (41359612356830393386083710311691975562289) (10060359710623457372769863871145506250000) := rfl
  have hInt2 : (10060359710623457372769863871145506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3502768427706643959374468238448494555391 : Int) * 41359612356830393386083710311691975562289 + (14400394072660156216759771459905780565565 : Int) * 10060359710623457372769863871145506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082P01LogArgument.num = (41359612356830393386083710311691975562289 : Int) ∧ q11EdgeS001G031082P01LogArgument.den = (10060359710623457372769863871145506250000 : Nat) := N3.canonical hInt2 (-3502768427706643959374468238448494555391) (14400394072660156216759771459905780565565) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41359612356830393386083710311691975562289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41359612356830393386083710311691975562289 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41359612356830393386083710311691975562289 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (41359612356830393386083710311691975562289 : Int) * 1 * (40241438842493829491079455484582025000000 : Int) = (41359612356830393386083710311691975562289 : Int) * 10060359710623457372769863871145506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082P01LogArgument / pow2z (2 : Int)) = N3.frac (41359612356830393386083710311691975562289) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (41359612356830393386083710311691975562289 : Int) * 3 ≤ (4 : Int) * 40241438842493829491079455484582025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36886918299484137806066691003252173313133 rfl
  have hBridge42 : (q11EdgeS001G031082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt45 : (2 : Int) * 40241438842493829491079455484582025000000 ≤ (41359612356830393386083710311691975562289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43595959385503521176092219965911876686867 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G031082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41359612356830393386083710311691975562289 : Int) - (Nat.log2 10060359710623457372769863871145506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G031082P01LogDown_exact : rdn (q11EdgeS001G031082P01LogArgument / pow2z q11EdgeS001G031082P01LogK) = q11EdgeS001G031082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P01LogArgument = N3.frac (41359612356830393386083710311691975562289) (10060359710623457372769863871145506250000) := rfl
  have hInt10 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41359612356830393386083710311691975562289 : Int) * 1 * (40241438842493829491079455484582025000000 : Int) = (41359612356830393386083710311691975562289 : Int) * 10060359710623457372769863871145506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P01LogArgument / pow2z q11EdgeS001G031082P01LogK) = N3.frac (41359612356830393386083710311691975562289) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40241438842493829491079455484582025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1130063338058 : Int) * 40241438842493829491079455484582025000000 ≤ (41359612356830393386083710311691975562289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37512931926591951994301250804383820539264 rfl
  have hInt18 : (41359612356830393386083710311691975562289 : Int) * 1099511627776 < ((1130063338058 : Int)+1) * 40241438842493829491079455484582025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2728506915901877496778204680198204460735 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082P01LogArgument / pow2z q11EdgeS001G031082P01LogK)) = N3.frac (1130063338058) 1099511627776 := root129_rdn_cert (1130063338058 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P01LogDown = N3.frac (565031669029) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130063338058 : Int) * 549755813888 = (565031669029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082P01LogArgument / pow2z q11EdgeS001G031082P01LogK)) = q11EdgeS001G031082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P01LogUp_exact : rup (q11EdgeS001G031082P01LogArgument / pow2z q11EdgeS001G031082P01LogK) = q11EdgeS001G031082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P01LogArgument = N3.frac (41359612356830393386083710311691975562289) (10060359710623457372769863871145506250000) := rfl
  have hInt10 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41359612356830393386083710311691975562289 : Int) * 1 * (40241438842493829491079455484582025000000 : Int) = (41359612356830393386083710311691975562289 : Int) * 10060359710623457372769863871145506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P01LogArgument / pow2z q11EdgeS001G031082P01LogK) = N3.frac (41359612356830393386083710311691975562289) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40241438842493829491079455484582025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1130063338059 : Int)-1) * 40241438842493829491079455484582025000000 < (41359612356830393386083710311691975562289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37512931926591951994301250804383820539263 rfl
  have hInt18 : (41359612356830393386083710311691975562289 : Int) * 1099511627776 ≤ (1130063338059 : Int) * 40241438842493829491079455484582025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2728506915901877496778204680198204460736 rfl
  have hBridge19 : (rup (q11EdgeS001G031082P01LogArgument / pow2z q11EdgeS001G031082P01LogK)) = N3.frac (1130063338059) 1099511627776 := root129_rup_cert (1130063338059 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P01LogUp = N3.frac (1130063338059) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130063338059 : Int) * 1099511627776 = (1130063338059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082P01LogArgument / pow2z q11EdgeS001G031082P01LogK)) = q11EdgeS001G031082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P01LogY_exact : logCoordinate q11EdgeS001G031082P01LogDown = q11EdgeS001G031082P01LogY := by
  have hBridge1 : q11EdgeS001G031082P01LogDown = N3.frac (565031669029) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((565031669029 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (15275855141 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082P01LogDown - (1 : Rat)) = N3.frac (15275855141) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((565031669029 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1114787482917 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082P01LogDown + (1 : Rat)) = N3.frac (1114787482917) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15275855141 : Int) * 549755813888 * (1114787482917 : Int) = (15275855141 : Int) * 549755813888 * (1114787482917 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082P01LogDown - (1 : Rat)) / (q11EdgeS001G031082P01LogDown + (1 : Rat))) = N3.frac (15275855141) (1114787482917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082P01LogDown = ((q11EdgeS001G031082P01LogDown - (1 : Rat)) / (q11EdgeS001G031082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082P01LogDown = N3.frac (15275855141) (1114787482917) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt23 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15275855141 : Int) * 1114787482917 = (15275855141 : Int) * 1114787482917 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082P01LogDown = q11EdgeS001G031082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082P01LogH0 : Rat := ((126813719841964886121269735673081834192374303721258201420678093182190854014670750049393394337214827176110648614401214223692 : Rat) / 126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985)
def q11EdgeS001G031082P01LogH1 : Rat := ((34015947097994848566992215421930242669802498817181477955520452422071754863554837981707393207923347 : Rat) / 102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865)
def q11EdgeS001G031082P01LogH2 : Rat := ((16423244970400688286611440464681473485078383142614889620161555143789915232 : Rat) / 82105211157827427047040098762375829925437536025660798949651608644077150785)
def q11EdgeS001G031082P01LogH3 : Rat := ((1887912846144568270467414285753210495498119924815 : Rat) / 13213459885757249903075301985931216651411575891413)
def q11EdgeS001G031082P01LogH4 : Rat := ((168794600228459575065268 : Rat) / 1518918050305847359457531)
def q11EdgeS001G031082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P01LogP1 : Rat := ((233351750288816129881 : Rat) / 1242751132068420566828889)
def q11EdgeS001G031082P01LogP2 : Rat := ((54453039362853998755332040379438661074161 : Rat) / 1544430376257340897762048284069882465749404974321)
def q11EdgeS001G031082P01LogP3 : Rat := ((12706712043867781693091799444972866494821041990417622349104841 : Rat) / 1919342598494667125774963347691902517737500842158304391030816825445959369)
def q11EdgeS001G031082P01LogP4 : Rat := ((2965133495852527022723118518196802328038143207376542683358936354632022082341853921 : Rat) / 2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041)
def q11EdgeS001G031082P01LogP5 : Rat := ((691919091097183303527376491095493103904658707285476680615245145401737778494530476405016708689865113401 : Rat) / 2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449)
def q11EdgeS001G031082P01LogP6 : Rat := ((161460530965774538030362040890820147000505918768871470450098325292069360555814080254225080473524343173019025690394009635281 : Rat) / 3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161)
theorem q11EdgeS001G031082P01LogH6_exact : hsum (q11EdgeS001G031082P01LogY ^ 2) 6 0 = q11EdgeS001G031082P01LogH6 := by
  have hBridge1 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt2 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge6 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge8 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082P01LogH5_exact : hsum (q11EdgeS001G031082P01LogY ^ 2) 5 1 = q11EdgeS001G031082P01LogH5 := by
  have hBridge1 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt2 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge6 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge8 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (233351750288816129881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1242751132068420566828889 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH6)) = q11EdgeS001G031082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 5 0 q11EdgeS001G031082P01LogH6 q11EdgeS001G031082P01LogH5 q11EdgeS001G031082P01LogH6_exact hBridge32
theorem q11EdgeS001G031082P01LogH4_exact : hsum (q11EdgeS001G031082P01LogY ^ 2) 4 2 = q11EdgeS001G031082P01LogH4 := by
  have hBridge1 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt2 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge6 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge8 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P01LogH4 = N3.frac (168794600228459575065268) (1518918050305847359457531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13670262452752626235117779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (233351750288816129881 : Int) * (1 : Int) * (13670262452752626235117779 : Int) = (233351750288816129881 : Int) * 1242751132068420566828889 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH5) = N3.frac (233351750288816129881) (13670262452752626235117779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13670262452752626235117779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1518918050305847359457531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13670262452752626235117779 + (233351750288816129881 : Int) * 9) * (1518918050305847359457531 : Int) = (168794600228459575065268 : Int) * 9 * 13670262452752626235117779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH5)) = N3.frac (168794600228459575065268) (1518918050305847359457531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1518918050305847359457531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1518918050305847359457531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168794600228459575065268 : Int) * 1518918050305847359457531 = (168794600228459575065268 : Int) * 1518918050305847359457531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH5)) = q11EdgeS001G031082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 4 1 q11EdgeS001G031082P01LogH5 q11EdgeS001G031082P01LogH4 q11EdgeS001G031082P01LogH5_exact hBridge32
theorem q11EdgeS001G031082P01LogH3_exact : hsum (q11EdgeS001G031082P01LogY ^ 2) 3 3 = q11EdgeS001G031082P01LogH3 := by
  have hBridge1 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt2 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge6 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge8 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P01LogH3 = N3.frac (1887912846144568270467414285753210495498119924815) (13213459885757249903075301985931216651411575891413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P01LogH4 = N3.frac (168794600228459575065268) (1518918050305847359457531) := rfl
  have hInt19 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1518918050305847359457531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1887637126536749986153614569418745235915939413059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (233351750288816129881 : Int) * (168794600228459575065268 : Int) * (1887637126536749986153614569418745235915939413059 : Int) = (39388515402612044828530904923608511740073108 : Int) * 1242751132068420566828889 * 1518918050305847359457531 := rfl
  have hBridge23 : ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH4) = N3.frac (39388515402612044828530904923608511740073108) (1887637126536749986153614569418745235915939413059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1887637126536749986153614569418745235915939413059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13213459885757249903075301985931216651411575891413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1887637126536749986153614569418745235915939413059 + (39388515402612044828530904923608511740073108 : Int) * 7) * (13213459885757249903075301985931216651411575891413 : Int) = (1887912846144568270467414285753210495498119924815 : Int) * 7 * 1887637126536749986153614569418745235915939413059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH4)) = N3.frac (1887912846144568270467414285753210495498119924815) (13213459885757249903075301985931216651411575891413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13213459885757249903075301985931216651411575891413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13213459885757249903075301985931216651411575891413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1887912846144568270467414285753210495498119924815 : Int) * 13213459885757249903075301985931216651411575891413 = (1887912846144568270467414285753210495498119924815 : Int) * 13213459885757249903075301985931216651411575891413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH4)) = q11EdgeS001G031082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 3 2 q11EdgeS001G031082P01LogH4 q11EdgeS001G031082P01LogH3 q11EdgeS001G031082P01LogH4_exact hBridge32
theorem q11EdgeS001G031082P01LogH2_exact : hsum (q11EdgeS001G031082P01LogY ^ 2) 2 4 = q11EdgeS001G031082P01LogH2 := by
  have hBridge1 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt2 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge6 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge8 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P01LogH2 = N3.frac (16423244970400688286611440464681473485078383142614889620161555143789915232) (82105211157827427047040098762375829925437536025660798949651608644077150785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P01LogH3 = N3.frac (1887912846144568270467414285753210495498119924815) (13213459885757249903075301985931216651411575891413) := rfl
  have hInt19 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13213459885757249903075301985931216651411575891413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16421042231565485409408019752475165985087507205132159789930321728815430157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (233351750288816129881 : Int) * (1887912846144568270467414285753210495498119924815 : Int) * (16421042231565485409408019752475165985087507205132159789930321728815430157 : Int) = (440547767040575440684142441261499998175187496545966046246682994897015 : Int) * 1242751132068420566828889 * 13213459885757249903075301985931216651411575891413 := rfl
  have hBridge23 : ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH3) = N3.frac (440547767040575440684142441261499998175187496545966046246682994897015) (16421042231565485409408019752475165985087507205132159789930321728815430157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16421042231565485409408019752475165985087507205132159789930321728815430157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82105211157827427047040098762375829925437536025660798949651608644077150785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16421042231565485409408019752475165985087507205132159789930321728815430157 + (440547767040575440684142441261499998175187496545966046246682994897015 : Int) * 5) * (82105211157827427047040098762375829925437536025660798949651608644077150785 : Int) = (16423244970400688286611440464681473485078383142614889620161555143789915232 : Int) * 5 * 16421042231565485409408019752475165985087507205132159789930321728815430157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH3)) = N3.frac (16423244970400688286611440464681473485078383142614889620161555143789915232) (82105211157827427047040098762375829925437536025660798949651608644077150785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82105211157827427047040098762375829925437536025660798949651608644077150785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82105211157827427047040098762375829925437536025660798949651608644077150785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16423244970400688286611440464681473485078383142614889620161555143789915232 : Int) * 82105211157827427047040098762375829925437536025660798949651608644077150785 = (16423244970400688286611440464681473485078383142614889620161555143789915232 : Int) * 82105211157827427047040098762375829925437536025660798949651608644077150785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH3)) = q11EdgeS001G031082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 2 3 q11EdgeS001G031082P01LogH3 q11EdgeS001G031082P01LogH2 q11EdgeS001G031082P01LogH3_exact hBridge32
theorem q11EdgeS001G031082P01LogH1_exact : hsum (q11EdgeS001G031082P01LogY ^ 2) 1 5 = q11EdgeS001G031082P01LogH1 := by
  have hBridge1 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt2 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge6 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge8 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P01LogH1 = N3.frac (34015947097994848566992215421930242669802498817181477955520452422071754863554837981707393207923347) (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P01LogH2 = N3.frac (16423244970400688286611440464681473485078383142614889620161555143789915232) (82105211157827427047040098762375829925437536025660798949651608644077150785) := rfl
  have hInt19 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82105211157827427047040098762375829925437536025660798949651608644077150785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (233351750288816129881 : Int) * (16423244970400688286611440464681473485078383142614889620161555143789915232 : Int) * (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 : Int) = (3832392959264996865324006391252000172949583032860540090104477082025936818350627788223292247392 : Int) * 1242751132068420566828889 * 82105211157827427047040098762375829925437536025660798949651608644077150785 := rfl
  have hBridge23 : ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH2) = N3.frac (3832392959264996865324006391252000172949583032860540090104477082025936818350627788223292247392) (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 + (3832392959264996865324006391252000172949583032860540090104477082025936818350627788223292247392 : Int) * 3) * (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 : Int) = (34015947097994848566992215421930242669802498817181477955520452422071754863554837981707393207923347 : Int) * 3 * 102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH2)) = N3.frac (34015947097994848566992215421930242669802498817181477955520452422071754863554837981707393207923347) (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34015947097994848566992215421930242669802498817181477955520452422071754863554837981707393207923347 : Int) * 102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 = (34015947097994848566992215421930242669802498817181477955520452422071754863554837981707393207923347 : Int) * 102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH2)) = q11EdgeS001G031082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 1 4 q11EdgeS001G031082P01LogH2 q11EdgeS001G031082P01LogH1 q11EdgeS001G031082P01LogH2_exact hBridge32
theorem q11EdgeS001G031082P01LogH0_exact : hsum (q11EdgeS001G031082P01LogY ^ 2) 0 6 = q11EdgeS001G031082P01LogH0 := by
  have hBridge1 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt2 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge6 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge8 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P01LogH0 = N3.frac (126813719841964886121269735673081834192374303721258201420678093182190854014670750049393394337214827176110648614401214223692) (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P01LogH1 = N3.frac (34015947097994848566992215421930242669802498817181477955520452422071754863554837981707393207923347) (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865) := rfl
  have hInt19 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (233351750288816129881 : Int) * (34015947097994848566992215421930242669802498817181477955520452422071754863554837981707393207923347 : Int) * (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 : Int) = (7937680793048873599172330923477760923739221436005754643508554345031315950666489647771935712897741267184776625444231707 : Int) * 1242751132068420566828889 * 102036344115106750710380674246616972008888647702445852246291043834969186780209462061757509747027865 := rfl
  have hBridge23 : ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH1) = N3.frac (7937680793048873599172330923477760923739221436005754643508554345031315950666489647771935712897741267184776625444231707) (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 + (7937680793048873599172330923477760923739221436005754643508554345031315950666489647771935712897741267184776625444231707 : Int) * 1) * (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 : Int) = (126813719841964886121269735673081834192374303721258201420678093182190854014670750049393394337214827176110648614401214223692 : Int) * 1 * 126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH1)) = N3.frac (126813719841964886121269735673081834192374303721258201420678093182190854014670750049393394337214827176110648614401214223692) (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126813719841964886121269735673081834192374303721258201420678093182190854014670750049393394337214827176110648614401214223692 : Int) * 126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 = (126813719841964886121269735673081834192374303721258201420678093182190854014670750049393394337214827176110648614401214223692 : Int) * 126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P01LogY ^ 2) * q11EdgeS001G031082P01LogH1)) = q11EdgeS001G031082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 0 5 q11EdgeS001G031082P01LogH1 q11EdgeS001G031082P01LogH0 q11EdgeS001G031082P01LogH1_exact hBridge32
theorem q11EdgeS001G031082P01LogP0_exact : (q11EdgeS001G031082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P01LogP0 := by
  have hBridge1 : q11EdgeS001G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082P01LogP1_exact : (q11EdgeS001G031082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P01LogP1 := by
  have hBridge1 : q11EdgeS001G031082P01LogP1 = N3.frac (233351750288816129881) (1242751132068420566828889) := rfl
  have hBridge2 : q11EdgeS001G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt4 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge8 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge10 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (233351750288816129881 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1 * 1242751132068420566828889 := rfl
  have hBridge15 : (q11EdgeS001G031082P01LogP0 * (q11EdgeS001G031082P01LogY ^ 2)) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233351750288816129881 : Int) * 1242751132068420566828889 = (233351750288816129881 : Int) * 1242751132068420566828889 := rfl
  have hBridge19 : (q11EdgeS001G031082P01LogP0 * (q11EdgeS001G031082P01LogY ^ 2)) = q11EdgeS001G031082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 0 q11EdgeS001G031082P01LogP0 q11EdgeS001G031082P01LogP1 q11EdgeS001G031082P01LogP0_exact hBridge19
theorem q11EdgeS001G031082P01LogP2_exact : (q11EdgeS001G031082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P01LogP2 := by
  have hBridge1 : q11EdgeS001G031082P01LogP2 = N3.frac (54453039362853998755332040379438661074161) (1544430376257340897762048284069882465749404974321) := rfl
  have hBridge2 : q11EdgeS001G031082P01LogP1 = N3.frac (233351750288816129881) (1242751132068420566828889) := rfl
  have hBridge3 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt4 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge8 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge10 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge9.trans hBridge8
  have hInt11 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1544430376257340897762048284069882465749404974321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233351750288816129881 : Int) * (233351750288816129881 : Int) * (1544430376257340897762048284069882465749404974321 : Int) = (54453039362853998755332040379438661074161 : Int) * 1242751132068420566828889 * 1242751132068420566828889 := rfl
  have hBridge15 : (q11EdgeS001G031082P01LogP1 * (q11EdgeS001G031082P01LogY ^ 2)) = N3.frac (54453039362853998755332040379438661074161) (1544430376257340897762048284069882465749404974321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1544430376257340897762048284069882465749404974321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1544430376257340897762048284069882465749404974321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54453039362853998755332040379438661074161 : Int) * 1544430376257340897762048284069882465749404974321 = (54453039362853998755332040379438661074161 : Int) * 1544430376257340897762048284069882465749404974321 := rfl
  have hBridge19 : (q11EdgeS001G031082P01LogP1 * (q11EdgeS001G031082P01LogY ^ 2)) = q11EdgeS001G031082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 1 q11EdgeS001G031082P01LogP1 q11EdgeS001G031082P01LogP2 q11EdgeS001G031082P01LogP1_exact hBridge19
theorem q11EdgeS001G031082P01LogP3_exact : (q11EdgeS001G031082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P01LogP3 := by
  have hBridge1 : q11EdgeS001G031082P01LogP3 = N3.frac (12706712043867781693091799444972866494821041990417622349104841) (1919342598494667125774963347691902517737500842158304391030816825445959369) := rfl
  have hBridge2 : q11EdgeS001G031082P01LogP2 = N3.frac (54453039362853998755332040379438661074161) (1544430376257340897762048284069882465749404974321) := rfl
  have hBridge3 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt4 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge8 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge10 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge9.trans hBridge8
  have hInt11 : (1544430376257340897762048284069882465749404974321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1919342598494667125774963347691902517737500842158304391030816825445959369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54453039362853998755332040379438661074161 : Int) * (233351750288816129881 : Int) * (1919342598494667125774963347691902517737500842158304391030816825445959369 : Int) = (12706712043867781693091799444972866494821041990417622349104841 : Int) * 1544430376257340897762048284069882465749404974321 * 1242751132068420566828889 := rfl
  have hBridge15 : (q11EdgeS001G031082P01LogP2 * (q11EdgeS001G031082P01LogY ^ 2)) = N3.frac (12706712043867781693091799444972866494821041990417622349104841) (1919342598494667125774963347691902517737500842158304391030816825445959369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1919342598494667125774963347691902517737500842158304391030816825445959369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1919342598494667125774963347691902517737500842158304391030816825445959369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12706712043867781693091799444972866494821041990417622349104841 : Int) * 1919342598494667125774963347691902517737500842158304391030816825445959369 = (12706712043867781693091799444972866494821041990417622349104841 : Int) * 1919342598494667125774963347691902517737500842158304391030816825445959369 := rfl
  have hBridge19 : (q11EdgeS001G031082P01LogP2 * (q11EdgeS001G031082P01LogY ^ 2)) = q11EdgeS001G031082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 2 q11EdgeS001G031082P01LogP2 q11EdgeS001G031082P01LogP3 q11EdgeS001G031082P01LogP2_exact hBridge19
theorem q11EdgeS001G031082P01LogP4_exact : (q11EdgeS001G031082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P01LogP4 := by
  have hBridge1 : q11EdgeS001G031082P01LogP4 = N3.frac (2965133495852527022723118518196802328038143207376542683358936354632022082341853921) (2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041) := rfl
  have hBridge2 : q11EdgeS001G031082P01LogP3 = N3.frac (12706712043867781693091799444972866494821041990417622349104841) (1919342598494667125774963347691902517737500842158304391030816825445959369) := rfl
  have hBridge3 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt4 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge8 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge10 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge9.trans hBridge8
  have hInt11 : (1919342598494667125774963347691902517737500842158304391030816825445959369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12706712043867781693091799444972866494821041990417622349104841 : Int) * (233351750288816129881 : Int) * (2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041 : Int) = (2965133495852527022723118518196802328038143207376542683358936354632022082341853921 : Int) * 1919342598494667125774963347691902517737500842158304391030816825445959369 * 1242751132068420566828889 := rfl
  have hBridge15 : (q11EdgeS001G031082P01LogP3 * (q11EdgeS001G031082P01LogY ^ 2)) = N3.frac (2965133495852527022723118518196802328038143207376542683358936354632022082341853921) (2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2965133495852527022723118518196802328038143207376542683358936354632022082341853921 : Int) * 2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041 = (2965133495852527022723118518196802328038143207376542683358936354632022082341853921 : Int) * 2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041 := rfl
  have hBridge19 : (q11EdgeS001G031082P01LogP3 * (q11EdgeS001G031082P01LogY ^ 2)) = q11EdgeS001G031082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 3 q11EdgeS001G031082P01LogP3 q11EdgeS001G031082P01LogP4 q11EdgeS001G031082P01LogP3_exact hBridge19
theorem q11EdgeS001G031082P01LogP5_exact : (q11EdgeS001G031082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P01LogP5 := by
  have hBridge1 : q11EdgeS001G031082P01LogP5 = N3.frac (691919091097183303527376491095493103904658707285476680615245145401737778494530476405016708689865113401) (2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449) := rfl
  have hBridge2 : q11EdgeS001G031082P01LogP4 = N3.frac (2965133495852527022723118518196802328038143207376542683358936354632022082341853921) (2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041) := rfl
  have hBridge3 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt4 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge8 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge10 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge9.trans hBridge8
  have hInt11 : (2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2965133495852527022723118518196802328038143207376542683358936354632022082341853921 : Int) * (233351750288816129881 : Int) * (2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449 : Int) = (691919091097183303527376491095493103904658707285476680615245145401737778494530476405016708689865113401 : Int) * 2385265187106391575047859917453383761246747608628604338224985440297980989667234178067058669411041 * 1242751132068420566828889 := rfl
  have hBridge15 : (q11EdgeS001G031082P01LogP4 * (q11EdgeS001G031082P01LogY ^ 2)) = N3.frac (691919091097183303527376491095493103904658707285476680615245145401737778494530476405016708689865113401) (2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (691919091097183303527376491095493103904658707285476680615245145401737778494530476405016708689865113401 : Int) * 2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449 = (691919091097183303527376491095493103904658707285476680615245145401737778494530476405016708689865113401 : Int) * 2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449 := rfl
  have hBridge19 : (q11EdgeS001G031082P01LogP4 * (q11EdgeS001G031082P01LogY ^ 2)) = q11EdgeS001G031082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 4 q11EdgeS001G031082P01LogP4 q11EdgeS001G031082P01LogP5 q11EdgeS001G031082P01LogP4_exact hBridge19
theorem q11EdgeS001G031082P01LogP6_exact : (q11EdgeS001G031082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P01LogP6 := by
  have hBridge1 : q11EdgeS001G031082P01LogP6 = N3.frac (161460530965774538030362040890820147000505918768871470450098325292069360555814080254225080473524343173019025690394009635281) (3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161) := rfl
  have hBridge2 : q11EdgeS001G031082P01LogP5 = N3.frac (691919091097183303527376491095493103904658707285476680615245145401737778494530476405016708689865113401) (2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449) := rfl
  have hBridge3 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hInt4 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge8 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge10 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge9.trans hBridge8
  have hInt11 : (2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (691919091097183303527376491095493103904658707285476680615245145401737778494530476405016708689865113401 : Int) * (233351750288816129881 : Int) * (3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161 : Int) = (161460530965774538030362040890820147000505918768871470450098325292069360555814080254225080473524343173019025690394009635281 : Int) * 2964291011559861130465026156050455085410532676619220158426782497793798452697352602695352211983161986788548505298654363449 * 1242751132068420566828889 := rfl
  have hBridge15 : (q11EdgeS001G031082P01LogP5 * (q11EdgeS001G031082P01LogY ^ 2)) = N3.frac (161460530965774538030362040890820147000505918768871470450098325292069360555814080254225080473524343173019025690394009635281) (3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161460530965774538030362040890820147000505918768871470450098325292069360555814080254225080473524343173019025690394009635281 : Int) * 3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161 = (161460530965774538030362040890820147000505918768871470450098325292069360555814080254225080473524343173019025690394009635281 : Int) * 3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161 := rfl
  have hBridge19 : (q11EdgeS001G031082P01LogP5 * (q11EdgeS001G031082P01LogY ^ 2)) = q11EdgeS001G031082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01LogY ^ 2) 5 q11EdgeS001G031082P01LogP5 q11EdgeS001G031082P01LogP6 q11EdgeS001G031082P01LogP5_exact hBridge19
def q11EdgeS001G031082P01LogPositive : QI := ⟨((1554381718141 : Rat) / 1099511627776), ((1554381718143 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082P01LogPositive_exact : logPos q11EdgeS001G031082P01LogArgument q11EdgeS001G031082P01LogK = q11EdgeS001G031082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082P01LogArgument q11EdgeS001G031082P01LogK q11EdgeS001G031082P01LogDown q11EdgeS001G031082P01LogUp q11EdgeS001G031082P01LogY q11EdgeS001G031082P01LogH0 q11EdgeS001G031082P01LogP6 q11EdgeS001G031082P01LogPositive
    q11EdgeS001G031082P01LogDown_exact q11EdgeS001G031082P01LogUp_exact q11EdgeS001G031082P01LogY_exact q11EdgeS001G031082P01LogH0_exact q11EdgeS001G031082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P01LogDown = N3.frac (565031669029) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082P01LogUp = N3.frac (1130063338059) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P01LogY = N3.frac (15275855141) (1114787482917) := rfl
  have hBridge7 : q11EdgeS001G031082P01LogH0 = N3.frac (126813719841964886121269735673081834192374303721258201420678093182190854014670750049393394337214827176110648614401214223692) (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985) := rfl
  have hBridge8 : q11EdgeS001G031082P01LogP6 = N3.frac (161460530965774538030362040890820147000505918768871470450098325292069360555814080254225080473524343173019025690394009635281) (3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (565031669029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565031669028 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1114787482917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114787482916 rfl
  have hInt15 : (0 : Int) * 1114787482917 ≤ (15275855141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15275855141 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G031082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15275855141 : Int) * (126813719841964886121269735673081834192374303721258201420678093182190854014670750049393394337214827176110648614401214223692 : Int) * (141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 : Int) = (1937188014197213013197077841129358232161290590496677527160478953443247206943188666564352086817583405339616364021145314935627762200572 : Int) * 1114787482917 * 126805782161171837247670563342158356431450564499822195666034584627845822698720083559745622401501929434843463837775769991985 := rfl
  have hBridge21 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0) = N3.frac (1937188014197213013197077841129358232161290590496677527160478953443247206943188666564352086817583405339616364021145314935627762200572) (141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1937188014197213013197077841129358232161290590496677527160478953443247206943188666564352086817583405339616364021145314935627762200572 : Int) * (141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 : Int) = (3874376028394426026394155682258716464322581180993355054320957906886494413886377333128704173635166810679232728042290629871255524401144 : Int) * 1 * 141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) = N3.frac (3874376028394426026394155682258716464322581180993355054320957906886494413886377333128704173635166810679232728042290629871255524401144) (141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4106738865007967898192064332624958727763032376942588403284045867572737425683191969396848001363736537695798458388733084217660198512448848442037169794551875637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15275855141 : Int) * (161460530965774538030362040890820147000505918768871470450098325292069360555814080254225080473524343173019025690394009635281 : Int) * (4106738865007967898192064332624958727763032376942588403284045867572737425683191969396848001363736537695798458388733084217660198512448848442037169794551875637 : Int) = (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621 : Int) * 1114787482917 * 3683876010396260976904917395549970371880897695555398438228736317759429435625646159640076110016623549429625424841078875371145286862046608798878161 := rfl
  have hBridge31 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) = N3.frac (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621) (4106738865007967898192064332624958727763032376942588403284045867572737425683191969396848001363736537695798458388733084217660198512448848442037169794551875637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1114787482917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15275855141 : Int) * (15275855141 : Int) * (1242751132068420566828889 : Int) = (233351750288816129881 : Int) * 1114787482917 * 1114787482917 := rfl
  have hBridge36 : (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) = N3.frac (233351750288816129881) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G031082P01LogY ^ 2) = (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogY) := pow_two q11EdgeS001G031082P01LogY
  have hBridge38 : (q11EdgeS001G031082P01LogY ^ 2) = N3.frac (233351750288816129881) (1242751132068420566828889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1242751132068420566828889 - (233351750288816129881 : Int) * 1) * (1242751132068420566828889 : Int) = (1242517780318131750699008 : Int) * 1 * 1242751132068420566828889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2)) = N3.frac (1242517780318131750699008) (1242751132068420566828889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4106738865007967898192064332624958727763032376942588403284045867572737425683191969396848001363736537695798458388733084217660198512448848442037169794551875637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1242751132068420566828889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4105967741427872092826935802096108828219872690761162262693204022122232158955028317174119837295689528296427759886729830990163886993198445672586055583335972864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1242517780318131750699008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621 : Int) * 1242751132068420566828889 * (4105967741427872092826935802096108828219872690761162262693204022122232158955028317174119837295689528296427759886729830990163886993198445672586055583335972864 : Int) = (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621 : Int) * 4106738865007967898192064332624958727763032376942588403284045867572737425683191969396848001363736537695798458388733084217660198512448848442037169794551875637 * (1242517780318131750699008 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))) = N3.frac (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621) (4105967741427872092826935802096108828219872690761162262693204022122232158955028317174119837295689528296427759886729830990163886993198445672586055583335972864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4105967741427872092826935802096108828219872690761162262693204022122232158955028317174119837295689528296427759886729830990163886993198445672586055583335972864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2052983870713936046413467901048054414109936345380581131346602011061116079477514158587059918647844764148213879943364915495081943496599222836293027791667986432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621 : Int) * (2052983870713936046413467901048054414109936345380581131346602011061116079477514158587059918647844764148213879943364915495081943496599222836293027791667986432 : Int) = (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621 : Int) * 1 * 4105967741427872092826935802096108828219872690761162262693204022122232158955028317174119837295689528296427759886729830990163886993198445672586055583335972864 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2)))) = N3.frac (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621) (2052983870713936046413467901048054414109936345380581131346602011061116079477514158587059918647844764148213879943364915495081943496599222836293027791667986432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G031082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G031082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G031082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G031082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1130063338059 : Int) * 549755813888 - (565031669029 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G031082P01LogUp - q11EdgeS001G031082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1130063338058 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (565031669029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1130063338058 : Int) = (1 : Int) * 1099511627776 * (565031669029 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G031082P01LogUp - q11EdgeS001G031082P01LogDown) / q11EdgeS001G031082P01LogDown) = N3.frac (1) (1130063338058) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2052983870713936046413467901048054414109936345380581131346602011061116079477514158587059918647844764148213879943364915495081943496599222836293027791667986432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3874376028394426026394155682258716464322581180993355054320957906886494413886377333128704173635166810679232728042290629871255524401144 : Int) * 2052983870713936046413467901048054414109936345380581131346602011061116079477514158587059918647844764148213879943364915495081943496599222836293027791667986432 - (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621 : Int) * 141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245) * (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 : Int) = (21662914963132895487608992436419731917851401830759513782891047691752979105329992104976193966799442724478894402250288490032281851590197884974750965794127489099 : Int) * 141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 * 2052983870713936046413467901048054414109936345380581131346602011061116079477514158587059918647844764148213879943364915495081943496599222836293027791667986432 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))))) = N3.frac (21662914963132895487608992436419731917851401830759513782891047691752979105329992104976193966799442724478894402250288490032281851590197884974750965794127489099) (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G031082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21662914963132895487608992436419731917851401830759513782891047691752979105329992104976193966799442724478894402250288490032281851590197884974750965794127489099 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320) * (75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 : Int) = (106562452400955876435994969414644790576568528880336384423746786794701338425687097967852675546424408931257914484561266703716939292668319669143999093707470228900086110176438363 : Int) * 790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))))) + ((q11EdgeS001G031082P01LogK : Rat) * L2.lo)) = N3.frac (106562452400955876435994969414644790576568528880336384423746786794701338425687097967852675546424408931257914484561266703716939292668319669143999093707470228900086110176438363) (75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2052983870713936046413467901048054414109936345380581131346602011061116079477514158587059918647844764148213879943364915495081943496599222836293027791667986432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3874376028394426026394155682258716464322581180993355054320957906886494413886377333128704173635166810679232728042290629871255524401144 : Int) * 2052983870713936046413467901048054414109936345380581131346602011061116079477514158587059918647844764148213879943364915495081943496599222836293027791667986432 + (2466447682022116671818005996433287162264054068826393642643364086368348067975115135291690782522625552048210936083416406402710798829621 : Int) * 141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245) * (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 : Int) = (21662914963132895487610891601134888947688701695376767414005991013385975428434827495322697594811783563133069004152830911707358974010982115607681053109226297269 : Int) * 141361498714774172856439052429840125196234493253875542600586960947945865874259225989124735581779864674988097407623563449216499414420245 * 2052983870713936046413467901048054414109936345380581131346602011061116079477514158587059918647844764148213879943364915495081943496599222836293027791667986432 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))))) = N3.frac (21662914963132895487610891601134888947688701695376767414005991013385975428434827495322697594811783563133069004152830911707358974010982115607681053109226297269) (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1130063338058 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((21662914963132895487610891601134888947688701695376767414005991013385975428434827495322697594811783563133069004152830911707358974010982115607681053109226297269 : Int) * 1130063338058 + (1 : Int) * 790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320) * (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 : Int) = (21662914963832324239616204873454211789139010053781548799971143362379765135836953558781911983886481280751696648345268150490725409190539542331116947851980560309 : Int) * 790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 * 1130063338058 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))))) + ((q11EdgeS001G031082P01LogUp - q11EdgeS001G031082P01LogDown) / q11EdgeS001G031082P01LogDown)) = N3.frac (21662914963832324239616204873454211789139010053781548799971143362379765135836953558781911983886481280751696648345268150490725409190539542331116947851980560309) (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G031082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((21662914963832324239616204873454211789139010053781548799971143362379765135836953558781911983886481280751696648345268150490725409190539542331116947851980560309 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320) * (75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 : Int) = (106562452401022579159840261507681843744581718053732403111561951995561346045701655329676976064296716180173094536694237525941801224007271985646339322603633642214328056530311077 : Int) * 790398790224865377869185141903500949432325492971523735568441774258529690598842951056018068679420234197062343778195492465606548246190700791972815699792174776320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))))) + ((q11EdgeS001G031082P01LogUp - q11EdgeS001G031082P01LogDown) / q11EdgeS001G031082P01LogDown)) + ((q11EdgeS001G031082P01LogK : Rat) * L2.hi)) = N3.frac (106562452401022579159840261507681843744581718053732403111561951995561346045701655329676976064296716180173094536694237525941801224007271985646339322603633642214328056530311077) (75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1554381718141 : Int) * 75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 ≤ (106562452400955876435994969414644790576568528880336384423746786794701338425687097967852675546424408931257914484561266703716939292668319669143999093707470228900086110176438363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72626031509946019573408334377108492189006991944705638722860150230729221691944954136864166540785410194994516458460563849007301614070054123268015248781285066663823064262770688 rfl
  have hInt114 : (106562452400955876435994969414644790576568528880336384423746786794701338425687097967852675546424408931257914484561266703716939292668319669143999093707470228900086110176438363 : Int) * 1099511627776 < ((1554381718141 : Int)+1) * 75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2752271085656528822624489367045574796345094405880655028707859551921696372062132717690779279014035357551254546997838066123938109725903517568015301201946933336176935737229311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))))) + ((q11EdgeS001G031082P01LogK : Rat) * L2.lo))) = N3.frac (1554381718141) 1099511627776 := root129_rdn_cert (1554381718141 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1554381718143 : Int)-1) * 75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 < (106562452401022579159840261507681843744581718053732403111561951995561346045701655329676976064296716180173094536694237525941801224007271985646339322603633642214328056530311077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70588149386573590386727874877393669081331326911487211987229113830047945343498730600689544088519993919296034996173221957222670602208148469421050953236486505708878955913674751 rfl
  have hInt118 : (106562452401022579159840261507681843744581718053732403111561951995561346045701655329676976064296716180173094536694237525941801224007271985646339322603633642214328056530311077 : Int) * 1099511627776 ≤ (1554381718143 : Int) * 75378302595602548396032823744154066985352086350586293751568009782650918064007086854554945819799445552545771005458401915131239723795957640836030549983232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4790153209028958009304948866760397904020759439099081764338895952602972720508356253865401731279451633249736009285179957908569121587809171414979596746745494291121044086325248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))))) + ((q11EdgeS001G031082P01LogUp - q11EdgeS001G031082P01LogDown) / q11EdgeS001G031082P01LogDown)) + ((q11EdgeS001G031082P01LogK : Rat) * L2.hi))) = N3.frac (1554381718143) 1099511627776 := root129_rup_cert (1554381718143 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G031082P01LogPositive.lo = N3.frac (1554381718141) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G031082P01LogPositive.hi = N3.frac (1554381718143) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1554381718141 : Int) * 1099511627776 = (1554381718141 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))))) + ((q11EdgeS001G031082P01LogK : Rat) * L2.lo))) = q11EdgeS001G031082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1554381718143 : Int) * 1099511627776 = (1554381718143 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P01LogY * q11EdgeS001G031082P01LogP6) / ((1 : Rat) - (q11EdgeS001G031082P01LogY ^ 2))))) + ((q11EdgeS001G031082P01LogUp - q11EdgeS001G031082P01LogDown) / q11EdgeS001G031082P01LogDown)) + ((q11EdgeS001G031082P01LogK : Rat) * L2.hi))) = q11EdgeS001G031082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G031082P01LogValue : QI := ⟨((1554381718141 : Rat) / 1099511627776), ((1554381718143 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082P01LogValue_exact : logI q11EdgeS001G031082P01LogArgument = q11EdgeS001G031082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082P01LogArgument q11EdgeS001G031082P01LogK q11EdgeS001G031082P01LogPositive q11EdgeS001G031082P01LogValue q11EdgeS001G031082P01LogK_exact q11EdgeS001G031082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P01LogArgument = N3.frac (41359612356830393386083710311691975562289) (10060359710623457372769863871145506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10060359710623457372769863871145506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10060359710623457372769863871145506249999 rfl
  have hInt7 : (0 : Int) * 10060359710623457372769863871145506250000 < (41359612356830393386083710311691975562289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41359612356830393386083710311691975562288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P01LogPositive.lo = N3.frac (1554381718141) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G031082P01LogPositive.hi = N3.frac (1554381718143) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G031082P01LogValue.lo = N3.frac (1554381718141) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G031082P01LogValue.hi = N3.frac (1554381718143) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1554381718141 : Int) * 1099511627776 = (1554381718141 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G031082P01LogPositive.lo = q11EdgeS001G031082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1554381718143 : Int) * 1099511627776 = (1554381718143 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G031082P01LogPositive.hi = q11EdgeS001G031082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082P01AtanMagnitude : Rat := ((202981733863060661767 : Rat) / 12570921795000000000)
def q11EdgeS001G031082P01AtanReduced : Rat := ((12570921795000000000 : Rat) / 202981733863060661767)
def q11EdgeS001G031082P01AtanRatio : Rat := ((12570921795000000000 : Rat) / 202981733863060661767)
def q11EdgeS001G031082P01AtanDown : Rat := ((34047089909 : Rat) / 549755813888)
def q11EdgeS001G031082P01AtanUp : Rat := ((68094179819 : Rat) / 1099511627776)
def q11EdgeS001G031082P01AtanIndex : Nat := 0
theorem q11EdgeS001G031082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082P01AtanArgument = q11EdgeS001G031082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082P01AtanArgument = N3.frac (202981733863060661767) (12570921795000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12570921795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12570921794999999999 rfl
  have hInt5 : (0 : Int) * 12570921795000000000 ≤ (202981733863060661767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202981733863060661767 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082P01AtanMagnitude = N3.frac (202981733863060661767) (12570921795000000000) := rfl
  have hInt8 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202981733863060661767 : Int) * 12570921795000000000 = (202981733863060661767 : Int) * 12570921795000000000 := rfl
  have hBridge11 : q11EdgeS001G031082P01AtanArgument = q11EdgeS001G031082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082P01AtanMagnitude = q11EdgeS001G031082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G031082P01AtanMagnitude = N3.frac (202981733863060661767) (12570921795000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12570921795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12570921794999999999 rfl
  have hInt5 : (1 : Int) * 12570921795000000000 < (202981733863060661767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190410812068060661766 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12570921795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12570921795000000000 * (202981733863060661767 : Int) = (12570921795000000000 : Int) * 1 * (202981733863060661767 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082P01AtanMagnitude) = N3.frac (12570921795000000000) (202981733863060661767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082P01AtanReduced = N3.frac (12570921795000000000) (202981733863060661767) := rfl
  have hInt14 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12570921795000000000 : Int) * 202981733863060661767 = (12570921795000000000 : Int) * 202981733863060661767 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082P01AtanMagnitude) = q11EdgeS001G031082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082P01AtanIndex_exact : atIdx q11EdgeS001G031082P01AtanReduced = q11EdgeS001G031082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G031082P01AtanReduced = N3.frac (12570921795000000000) (202981733863060661767) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (202981733863060661767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202981733863060661766 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12570921795000000000 : Int) * 8 < (1 : Int) * 202981733863060661767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102414359503060661766 rfl
  have hBridge13 : q11EdgeS001G031082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082P01AtanIndex]
theorem q11EdgeS001G031082P01AtanRatio_exact : (q11EdgeS001G031082P01AtanReduced - (q11EdgeS001G031082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082P01AtanReduced * ((q11EdgeS001G031082P01AtanIndex : Rat) / 4)) = q11EdgeS001G031082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G031082P01AtanReduced = N3.frac (12570921795000000000) (202981733863060661767) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12570921795000000000 : Int) * 1 - (0 : Int) * 202981733863060661767) * (202981733863060661767 : Int) = (12570921795000000000 : Int) * 202981733863060661767 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082P01AtanReduced - ((q11EdgeS001G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12570921795000000000) (202981733863060661767) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12570921795000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 202981733863060661767 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082P01AtanReduced * ((q11EdgeS001G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082P01AtanReduced * ((q11EdgeS001G031082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12570921795000000000 : Int) * 1 * (202981733863060661767 : Int) = (12570921795000000000 : Int) * 202981733863060661767 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P01AtanReduced - ((q11EdgeS001G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P01AtanReduced * ((q11EdgeS001G031082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12570921795000000000) (202981733863060661767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082P01AtanRatio = N3.frac (12570921795000000000) (202981733863060661767) := rfl
  have hInt35 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (202981733863060661767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12570921795000000000 : Int) * 202981733863060661767 = (12570921795000000000 : Int) * 202981733863060661767 := rfl
  have hBridge38 : ((q11EdgeS001G031082P01AtanReduced - ((q11EdgeS001G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P01AtanReduced * ((q11EdgeS001G031082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082P01AtanDown_exact : rdn q11EdgeS001G031082P01AtanRatio = q11EdgeS001G031082P01AtanDown := by
  have hBridge1 : q11EdgeS001G031082P01AtanRatio = N3.frac (12570921795000000000) (202981733863060661767) := rfl
  have hInt2 : 0 < (202981733863060661767 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68094179818 : Int) * 202981733863060661767 ≤ (12570921795000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24573287715824381594 rfl
  have hInt4 : (12570921795000000000 : Int) * 1099511627776 < ((68094179818 : Int)+1) * 202981733863060661767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178408446147236280172 rfl
  have hBridge5 : (rdn q11EdgeS001G031082P01AtanRatio) = N3.frac (68094179818) 1099511627776 := root129_rdn_cert (68094179818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68094179818 : Int) * 549755813888 = (34047089909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082P01AtanRatio) = q11EdgeS001G031082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082P01AtanUp_exact : rup q11EdgeS001G031082P01AtanRatio = q11EdgeS001G031082P01AtanUp := by
  have hBridge1 : q11EdgeS001G031082P01AtanRatio = N3.frac (12570921795000000000) (202981733863060661767) := rfl
  have hInt2 : 0 < (202981733863060661767 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68094179819 : Int)-1) * 202981733863060661767 < (12570921795000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24573287715824381593 rfl
  have hInt4 : (12570921795000000000 : Int) * 1099511627776 ≤ (68094179819 : Int) * 202981733863060661767 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178408446147236280173 rfl
  have hBridge5 : (rup q11EdgeS001G031082P01AtanRatio) = N3.frac (68094179819) 1099511627776 := root129_rup_cert (68094179819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P01AtanUp = N3.frac (68094179819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68094179819 : Int) * 1099511627776 = (68094179819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082P01AtanRatio) = q11EdgeS001G031082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082P01AtanH0 : Rat := ((1246663330222765371609642330252592769022344467887267180853556634323560437463474196131581554743058823094025162361130477531 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G031082P01AtanH1 : Rat := ((1373550836602913009017919707734857819015966130801471212191918061501475076084347733410971079817229 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G031082P01AtanH2 : Rat := ((2725626153863963841034831766979401067297238377664333999098952371342729931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G031082P01AtanH3 : Rat := ((9016149240638952248037676760873348514256295505679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G031082P01AtanH4 : Rat := ((3314113164958786463787455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G031082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P01AtanP1 : Rat := ((1159204331271529628281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G031082P01AtanP2 : Rat := ((1343754681638674203270038909056418035014961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G031082P01AtanP3 : Rat := ((1557686247121946522734806168284292409176348394501047802603712041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G031082P01AtanP4 : Rat := ((1805676644425854661964025320116009034402467051065275029752076728910047365443493831521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G031082P01AtanP5 : Rat := ((2093148187094292440581874844300961799680039767588204597519865574292452425225973352695902762233813570845401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G031082P01AtanP6 : Rat := ((2426386444472853851681831747501530341473761421598382176787662858502357425834120160741166499820229712231632694732435992448385681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G031082P01AtanH6_exact : hsum (-q11EdgeS001G031082P01AtanDown ^ 2) 6 0 = q11EdgeS001G031082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge8 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (-1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082P01AtanH5_exact : hsum (-q11EdgeS001G031082P01AtanDown ^ 2) 5 1 = q11EdgeS001G031082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge8 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (-1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1159204331271529628281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH6)) = q11EdgeS001G031082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P01AtanDown ^ 2) 5 0 q11EdgeS001G031082P01AtanH6 q11EdgeS001G031082P01AtanH5 q11EdgeS001G031082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ebcc6311d497919 : q11EdgeS001G031082P01AtanH4 = N3.frac (3314113164958786463787455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanH4_exact : hsum (-q11EdgeS001G031082P01AtanDown ^ 2) 4 2 = q11EdgeS001G031082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge8 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (-1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P01AtanH4 = N3.frac (3314113164958786463787455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3ebcc6311d497919
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1159204331271529628281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1159204331271529628281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH5) = N3.frac (-1159204331271529628281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1159204331271529628281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314113164958786463787455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH5)) = N3.frac (3314113164958786463787455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314113164958786463787455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314113164958786463787455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH5)) = q11EdgeS001G031082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P01AtanDown ^ 2) 4 1 q11EdgeS001G031082P01AtanH5 q11EdgeS001G031082P01AtanH4 q11EdgeS001G031082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_da4c6d058ccad20c : q11EdgeS001G031082P01AtanH3 = N3.frac (9016149240638952248037676760873348514256295505679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanH3_exact : hsum (-q11EdgeS001G031082P01AtanDown ^ 2) 3 3 = q11EdgeS001G031082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge8 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (-1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P01AtanH3 = N3.frac (9016149240638952248037676760873348514256295505679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da4c6d058ccad20c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P01AtanH4 = N3.frac (3314113164958786463787455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3ebcc6311d497919
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1159204331271529628281 : Int) * (3314113164958786463787455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3841734335144222621089020222664667123541014855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH4) = N3.frac (-3841734335144222621089020222664667123541014855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3841734335144222621089020222664667123541014855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9016149240638952248037676760873348514256295505679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH4)) = N3.frac (9016149240638952248037676760873348514256295505679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9016149240638952248037676760873348514256295505679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9016149240638952248037676760873348514256295505679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH4)) = q11EdgeS001G031082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P01AtanDown ^ 2) 3 2 q11EdgeS001G031082P01AtanH4 q11EdgeS001G031082P01AtanH3 q11EdgeS001G031082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d64aa53b233471d6 : q11EdgeS001G031082P01AtanH2 = N3.frac (2725626153863963841034831766979401067297238377664333999098952371342729931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanH2_exact : hsum (-q11EdgeS001G031082P01AtanDown ^ 2) 2 4 = q11EdgeS001G031082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge8 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (-1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P01AtanH2 = N3.frac (2725626153863963841034831766979401067297238377664333999098952371342729931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d64aa53b233471d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P01AtanH3 = N3.frac (9016149240638952248037676760873348514256295505679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da4c6d058ccad20c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1159204331271529628281 : Int) * (9016149240638952248037676760873348514256295505679 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1493079893019883757866310896460202374680155063027815349081444256358257 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH3) = N3.frac (-1493079893019883757866310896460202374680155063027815349081444256358257) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1493079893019883757866310896460202374680155063027815349081444256358257 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2725626153863963841034831766979401067297238377664333999098952371342729931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH3)) = N3.frac (2725626153863963841034831766979401067297238377664333999098952371342729931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2725626153863963841034831766979401067297238377664333999098952371342729931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2725626153863963841034831766979401067297238377664333999098952371342729931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH3)) = q11EdgeS001G031082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P01AtanDown ^ 2) 2 3 q11EdgeS001G031082P01AtanH3 q11EdgeS001G031082P01AtanH2 q11EdgeS001G031082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e8a18299522a2702 : q11EdgeS001G031082P01AtanH1 = N3.frac (1373550836602913009017919707734857819015966130801471212191918061501475076084347733410971079817229) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanH1_exact : hsum (-q11EdgeS001G031082P01AtanDown ^ 2) 1 5 = q11EdgeS001G031082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge8 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (-1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P01AtanH1 = N3.frac (1373550836602913009017919707734857819015966130801471212191918061501475076084347733410971079817229) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e8a18299522a2702
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P01AtanH2 = N3.frac (2725626153863963841034831766979401067297238377664333999098952371342729931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d64aa53b233471d6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1159204331271529628281 : Int) * (2725626153863963841034831766979401067297238377664333999098952371342729931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-3159557642986067525746626319736317349058268373715143438011099790189981547705746096016202778611 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH2) = N3.frac (-3159557642986067525746626319736317349058268373715143438011099790189981547705746096016202778611) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-3159557642986067525746626319736317349058268373715143438011099790189981547705746096016202778611 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1373550836602913009017919707734857819015966130801471212191918061501475076084347733410971079817229 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH2)) = N3.frac (1373550836602913009017919707734857819015966130801471212191918061501475076084347733410971079817229) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1373550836602913009017919707734857819015966130801471212191918061501475076084347733410971079817229 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1373550836602913009017919707734857819015966130801471212191918061501475076084347733410971079817229 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH2)) = q11EdgeS001G031082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P01AtanDown ^ 2) 1 4 q11EdgeS001G031082P01AtanH2 q11EdgeS001G031082P01AtanH1 q11EdgeS001G031082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6892538c7158ec66 : q11EdgeS001G031082P01AtanH0 = N3.frac (1246663330222765371609642330252592769022344467887267180853556634323560437463474196131581554743058823094025162361130477531) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanH0_exact : hsum (-q11EdgeS001G031082P01AtanDown ^ 2) 0 6 = q11EdgeS001G031082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge8 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (-1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P01AtanH0 = N3.frac (1246663330222765371609642330252592769022344467887267180853556634323560437463474196131581554743058823094025162361130477531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6892538c7158ec66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P01AtanH1 = N3.frac (1373550836602913009017919707734857819015966130801471212191918061501475076084347733410971079817229) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e8a18299522a2702
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1159204331271529628281 : Int) * (1373550836602913009017919707734857819015966130801471212191918061501475076084347733410971079817229 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1592226079011729835357660119956916322581672201078169587045300722944028257557436038022400211695304406728812371789453349 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH1) = N3.frac (-1592226079011729835357660119956916322581672201078169587045300722944028257557436038022400211695304406728812371789453349) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1592226079011729835357660119956916322581672201078169587045300722944028257557436038022400211695304406728812371789453349 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246663330222765371609642330252592769022344467887267180853556634323560437463474196131581554743058823094025162361130477531 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH1)) = N3.frac (1246663330222765371609642330252592769022344467887267180853556634323560437463474196131581554743058823094025162361130477531) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246663330222765371609642330252592769022344467887267180853556634323560437463474196131581554743058823094025162361130477531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246663330222765371609642330252592769022344467887267180853556634323560437463474196131581554743058823094025162361130477531 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P01AtanDown ^ 2)) * q11EdgeS001G031082P01AtanH1)) = q11EdgeS001G031082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P01AtanDown ^ 2) 0 5 q11EdgeS001G031082P01AtanH1 q11EdgeS001G031082P01AtanH0 q11EdgeS001G031082P01AtanH1_exact hBridge33
theorem q11EdgeS001G031082P01AtanP0_exact : (q11EdgeS001G031082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_644b9da8264e6895 : q11EdgeS001G031082P01AtanP1 = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanP1_exact : (q11EdgeS001G031082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G031082P01AtanP1 = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_644b9da8264e6895
  have hBridge2 : q11EdgeS001G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge10 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1159204331271529628281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P01AtanP0 * (q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1159204331271529628281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1159204331271529628281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P01AtanP0 * (q11EdgeS001G031082P01AtanDown ^ 2)) = q11EdgeS001G031082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01AtanDown ^ 2) 0 q11EdgeS001G031082P01AtanP0 q11EdgeS001G031082P01AtanP1 q11EdgeS001G031082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a998a6d28996b18 : q11EdgeS001G031082P01AtanP2 = N3.frac (1343754681638674203270038909056418035014961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanP2_exact : (q11EdgeS001G031082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G031082P01AtanP2 = N3.frac (1343754681638674203270038909056418035014961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a998a6d28996b18
  have hBridge2 : q11EdgeS001G031082P01AtanP1 = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_644b9da8264e6895
  have hBridge3 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge10 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1159204331271529628281 : Int) * (1159204331271529628281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1343754681638674203270038909056418035014961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P01AtanP1 * (q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (1343754681638674203270038909056418035014961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1343754681638674203270038909056418035014961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1343754681638674203270038909056418035014961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P01AtanP1 * (q11EdgeS001G031082P01AtanDown ^ 2)) = q11EdgeS001G031082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01AtanDown ^ 2) 1 q11EdgeS001G031082P01AtanP1 q11EdgeS001G031082P01AtanP2 q11EdgeS001G031082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb6ed38ee4f60722 : q11EdgeS001G031082P01AtanP3 = N3.frac (1557686247121946522734806168284292409176348394501047802603712041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanP3_exact : (q11EdgeS001G031082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G031082P01AtanP3 = N3.frac (1557686247121946522734806168284292409176348394501047802603712041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb6ed38ee4f60722
  have hBridge2 : q11EdgeS001G031082P01AtanP2 = N3.frac (1343754681638674203270038909056418035014961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a998a6d28996b18
  have hBridge3 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge10 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1343754681638674203270038909056418035014961 : Int) * (1159204331271529628281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1557686247121946522734806168284292409176348394501047802603712041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P01AtanP2 * (q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (1557686247121946522734806168284292409176348394501047802603712041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1557686247121946522734806168284292409176348394501047802603712041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1557686247121946522734806168284292409176348394501047802603712041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P01AtanP2 * (q11EdgeS001G031082P01AtanDown ^ 2)) = q11EdgeS001G031082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01AtanDown ^ 2) 2 q11EdgeS001G031082P01AtanP2 q11EdgeS001G031082P01AtanP3 q11EdgeS001G031082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afb65d1079ba95ae : q11EdgeS001G031082P01AtanP4 = N3.frac (1805676644425854661964025320116009034402467051065275029752076728910047365443493831521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanP4_exact : (q11EdgeS001G031082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G031082P01AtanP4 = N3.frac (1805676644425854661964025320116009034402467051065275029752076728910047365443493831521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afb65d1079ba95ae
  have hBridge2 : q11EdgeS001G031082P01AtanP3 = N3.frac (1557686247121946522734806168284292409176348394501047802603712041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb6ed38ee4f60722
  have hBridge3 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge10 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1557686247121946522734806168284292409176348394501047802603712041 : Int) * (1159204331271529628281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1805676644425854661964025320116009034402467051065275029752076728910047365443493831521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P01AtanP3 * (q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (1805676644425854661964025320116009034402467051065275029752076728910047365443493831521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1805676644425854661964025320116009034402467051065275029752076728910047365443493831521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1805676644425854661964025320116009034402467051065275029752076728910047365443493831521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P01AtanP3 * (q11EdgeS001G031082P01AtanDown ^ 2)) = q11EdgeS001G031082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01AtanDown ^ 2) 3 q11EdgeS001G031082P01AtanP3 q11EdgeS001G031082P01AtanP4 q11EdgeS001G031082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_31171f63bee66a0c : q11EdgeS001G031082P01AtanP5 = N3.frac (2093148187094292440581874844300961799680039767588204597519865574292452425225973352695902762233813570845401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanP5_exact : (q11EdgeS001G031082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G031082P01AtanP5 = N3.frac (2093148187094292440581874844300961799680039767588204597519865574292452425225973352695902762233813570845401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_31171f63bee66a0c
  have hBridge2 : q11EdgeS001G031082P01AtanP4 = N3.frac (1805676644425854661964025320116009034402467051065275029752076728910047365443493831521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afb65d1079ba95ae
  have hBridge3 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge10 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1805676644425854661964025320116009034402467051065275029752076728910047365443493831521 : Int) * (1159204331271529628281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2093148187094292440581874844300961799680039767588204597519865574292452425225973352695902762233813570845401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P01AtanP4 * (q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (2093148187094292440581874844300961799680039767588204597519865574292452425225973352695902762233813570845401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2093148187094292440581874844300961799680039767588204597519865574292452425225973352695902762233813570845401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2093148187094292440581874844300961799680039767588204597519865574292452425225973352695902762233813570845401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P01AtanP4 * (q11EdgeS001G031082P01AtanDown ^ 2)) = q11EdgeS001G031082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01AtanDown ^ 2) 4 q11EdgeS001G031082P01AtanP4 q11EdgeS001G031082P01AtanP5 q11EdgeS001G031082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa8af2a439ac711c : q11EdgeS001G031082P01AtanP6 = N3.frac (2426386444472853851681831747501530341473761421598382176787662858502357425834120160741166499820229712231632694732435992448385681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanP6_exact : (q11EdgeS001G031082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G031082P01AtanP6 = N3.frac (2426386444472853851681831747501530341473761421598382176787662858502357425834120160741166499820229712231632694732435992448385681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa8af2a439ac711c
  have hBridge2 : q11EdgeS001G031082P01AtanP5 = N3.frac (2093148187094292440581874844300961799680039767588204597519865574292452425225973352695902762233813570845401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_31171f63bee66a0c
  have hBridge3 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34047089909 : Int) * (34047089909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1159204331271529628281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P01AtanDown ^ 2) = (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanDown) := pow_two q11EdgeS001G031082P01AtanDown
  have hBridge10 : (q11EdgeS001G031082P01AtanDown ^ 2) = N3.frac (1159204331271529628281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2093148187094292440581874844300961799680039767588204597519865574292452425225973352695902762233813570845401 : Int) * (1159204331271529628281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2426386444472853851681831747501530341473761421598382176787662858502357425834120160741166499820229712231632694732435992448385681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P01AtanP5 * (q11EdgeS001G031082P01AtanDown ^ 2)) = N3.frac (2426386444472853851681831747501530341473761421598382176787662858502357425834120160741166499820229712231632694732435992448385681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2426386444472853851681831747501530341473761421598382176787662858502357425834120160741166499820229712231632694732435992448385681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2426386444472853851681831747501530341473761421598382176787662858502357425834120160741166499820229712231632694732435992448385681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P01AtanP5 * (q11EdgeS001G031082P01AtanDown ^ 2)) = q11EdgeS001G031082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P01AtanDown ^ 2) 5 q11EdgeS001G031082P01AtanP5 q11EdgeS001G031082P01AtanP6 q11EdgeS001G031082P01AtanP5_exact hBridge19
def q11EdgeS001G031082P01AtanSeries : QI := ⟨((166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Rat) / (6435 * 2 ^ 507)), ((166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G031082P01AtanShifted : QI := ⟨((166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Rat) / (6435 * 2 ^ 507)), ((166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G031082P01AtanPositive : QI := ⟨((77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353 : Rat) / (122737884521484375 * 2 ^ 507)), ((77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G031082P01AtanValue : QI := ⟨((829550752319 : Rat) / 549755813888), ((12961730505 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_4d5d09c46da7245a : q11EdgeS001G031082P01AtanSeries.lo = N3.frac (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c65f6c1e6e5b6fc : q11EdgeS001G031082P01AtanSeries.hi = N3.frac (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanSeries_exact : atser q11EdgeS001G031082P01AtanRatio = q11EdgeS001G031082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082P01AtanRatio q11EdgeS001G031082P01AtanDown q11EdgeS001G031082P01AtanUp q11EdgeS001G031082P01AtanH0 q11EdgeS001G031082P01AtanP6 q11EdgeS001G031082P01AtanSeries
    q11EdgeS001G031082P01AtanDown_exact q11EdgeS001G031082P01AtanUp_exact q11EdgeS001G031082P01AtanH0_exact q11EdgeS001G031082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P01AtanDown = N3.frac (34047089909) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082P01AtanUp = N3.frac (68094179819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P01AtanH0 = N3.frac (1246663330222765371609642330252592769022344467887267180853556634323560437463474196131581554743058823094025162361130477531) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6892538c7158ec66
  have hBridge7 : q11EdgeS001G031082P01AtanP6 = N3.frac (2426386444472853851681831747501530341473761421598382176787662858502357425834120160741166499820229712231632694732435992448385681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa8af2a439ac711c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (34047089909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34047089909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (34047089909 : Int) * (1246663330222765371609642330252592769022344467887267180853556634323560437463474196131581554743058823094025162361130477531 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (42445258490347849605805288469442296687267032128126548982826006091237697611314277859193457188702929143558000263617732095378061334679 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanH0) = N3.frac (42445258490347849605805288469442296687267032128126548982826006091237697611314277859193457188702929143558000263617732095378061334679) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34047089909 : Int) * (2426386444472853851681831747501530341473761421598382176787662858502357425834120160741166499820229712231632694732435992448385681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (82611397428946091198028276368995189651248626685575772462032690145409708365828088432664027896918193349383595391419198933477832322915193029 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanP6) = N3.frac (82611397428946091198028276368995189651248626685575772462032690145409708365828088432664027896918193349383595391419198933477832322915193029) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (82611397428946091198028276368995189651248626685575772462032690145409708365828088432664027896918193349383595391419198933477832322915193029 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (82611397428946091198028276368995189651248626685575772462032690145409708365828088432664027896918193349383595391419198933477832322915193029 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanP6) / (13 : Rat)) = N3.frac (82611397428946091198028276368995189651248626685575772462032690145409708365828088432664027896918193349383595391419198933477832322915193029) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((42445258490347849605805288469442296687267032128126548982826006091237697611314277859193457188702929143558000263617732095378061334679 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (82611397428946091198028276368995189651248626685575772462032690145409708365828088432664027896918193349383595391419198933477832322915193029 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanH0) - ((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanP6) / (13 : Rat))) = N3.frac (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((42445258490347849605805288469442296687267032128126548982826006091237697611314277859193457188702929143558000263617732095378061334679 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (82611397428946091198028276368995189651248626685575772462032690145409708365828088432664027896918193349383595391419198933477832322915193029 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (166767798954895399488666058325643136835767619578204611787616926601054608241822837610059101057562295930731574570637574288445303523907435964237814633249451243 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanH0) + ((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanP6) / (13 : Rat))) = N3.frac (166767798954895399488666058325643136835767619578204611787616926601054608241822837610059101057562295930731574570637574288445303523907435964237814633249451243) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68094179819 : Int) * 549755813888 - (34047089909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G031082P01AtanUp - q11EdgeS001G031082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((166767798954895399488666058325643136835767619578204611787616926601054608241822837610059101057562295930731574570637574288445303523907435964237814633249451243 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanH0) + ((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P01AtanUp - q11EdgeS001G031082P01AtanDown)) = N3.frac (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082P01AtanSeries.lo = N3.frac (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d5d09c46da7245a
  have hBridge52 : q11EdgeS001G031082P01AtanSeries.hi = N3.frac (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c65f6c1e6e5b6fc
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanH0) - ((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanP6) / (13 : Rat))) = q11EdgeS001G031082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanH0) + ((q11EdgeS001G031082P01AtanDown * q11EdgeS001G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P01AtanUp - q11EdgeS001G031082P01AtanDown)) = q11EdgeS001G031082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f26aea250192a0ee : q11EdgeS001G031082P01AtanShifted.lo = N3.frac (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_151249021a1e0ec7 : q11EdgeS001G031082P01AtanShifted.hi = N3.frac (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanShifted_exact : atanS q11EdgeS001G031082P01AtanReduced = q11EdgeS001G031082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082P01AtanReduced q11EdgeS001G031082P01AtanRatio q11EdgeS001G031082P01AtanIndex q11EdgeS001G031082P01AtanSeries q11EdgeS001G031082P01AtanShifted
    q11EdgeS001G031082P01AtanIndex_exact q11EdgeS001G031082P01AtanRatio_exact q11EdgeS001G031082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P01AtanSeries.lo = N3.frac (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d5d09c46da7245a
  have hBridge5 : q11EdgeS001G031082P01AtanSeries.hi = N3.frac (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c65f6c1e6e5b6fc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082P01AtanSeries.lo) = N3.frac (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082P01AtanSeries.hi) = N3.frac (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082P01AtanShifted.lo = N3.frac (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f26aea250192a0ee
  have hBridge17 : q11EdgeS001G031082P01AtanShifted.hi = N3.frac (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_151249021a1e0ec7
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082P01AtanSeries.lo) = q11EdgeS001G031082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082P01AtanSeries.hi) = q11EdgeS001G031082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b1cde50e3e013e5c : q11EdgeS001G031082P01AtanPositive.lo = N3.frac (77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e7cb2d87deb49be : q11EdgeS001G031082P01AtanPositive.hi = N3.frac (77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P01AtanPositive_exact : atanP q11EdgeS001G031082P01AtanMagnitude = q11EdgeS001G031082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082P01AtanMagnitude q11EdgeS001G031082P01AtanReduced q11EdgeS001G031082P01AtanShifted q11EdgeS001G031082P01AtanPositive
    q11EdgeS001G031082P01AtanReduced_exact q11EdgeS001G031082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P01AtanMagnitude = N3.frac (202981733863060661767) (12570921795000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12570921795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12570921794999999999 rfl
  have hInt7 : (1 : Int) * 12570921795000000000 < (202981733863060661767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190410812068060661766 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082P01AtanShifted.lo = N3.frac (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f26aea250192a0ee
  have hBridge24 : q11EdgeS001G031082P01AtanShifted.hi = N3.frac (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_151249021a1e0ec7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (166767798957347603092338349586500141007364180268816456153833856454054934784204339946400066849246154545625809291635314315516379160910879289859911815371762923 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P01AtanShifted.hi) = N3.frac (77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (166767798954895317703382603669012850787774014272966857051476507881039870829459593654447818887754747593343956621626158398685866018900491821183814947208352533 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P01AtanShifted.lo) = N3.frac (77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082P01AtanPositive.lo = N3.frac (77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1cde50e3e013e5c
  have hBridge46 : q11EdgeS001G031082P01AtanPositive.hi = N3.frac (77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e7cb2d87deb49be
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P01AtanShifted.hi) = q11EdgeS001G031082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P01AtanShifted.lo) = q11EdgeS001G031082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082P01AtanValue_exact : atanI q11EdgeS001G031082P01AtanArgument = q11EdgeS001G031082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082P01AtanArgument q11EdgeS001G031082P01AtanMagnitude q11EdgeS001G031082P01AtanPositive q11EdgeS001G031082P01AtanValue
    q11EdgeS001G031082P01AtanMagnitude_exact q11EdgeS001G031082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P01AtanArgument = N3.frac (202981733863060661767) (12570921795000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12570921795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12570921794999999999 rfl
  have hInt7 : (0 : Int) * 12570921795000000000 ≤ (202981733863060661767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202981733863060661767 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P01AtanPositive.lo = N3.frac (77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1cde50e3e013e5c
  have hBridge10 : q11EdgeS001G031082P01AtanPositive.hi = N3.frac (77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e7cb2d87deb49be
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1659101504638 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24066546717560407106318151767165181617154019234806779704104563159752512032033512928159857074143843641995468991691148570756656580377446908769180544920295106028751896444928 rfl
  have hInt13 : (77599614878322064123750499715974559886981759043969156540515148661375224015009710409203161907498857574690589011698599571872380778890557771661141110624653374924416398340353 : Int) * 1099511627776 < ((1659101504638 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27359890200925122516569728357555522837226087128198889046688844930332011844587777991454017545282897694103055940830455572173795191772876588052521298433304893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G031082P01AtanPositive.lo) = N3.frac (1659101504638) 1099511627776 := root129_rdn_cert (1659101504638 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1659101504640 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24068262161987908941752358730198637657421795698894717100369919078378113015112039642971320033250517453048701944283958684106633472718094358354133222436543887170034410192895 rfl
  have hInt17 : (77599614878368837755846540018194842649453005504755296666759624353655780159414173861777307518090830281277676875968698441151111645550129054336320729794307931060563481775871 : Int) * 1099511627776 ≤ (1659101504640 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27358174756497620681135521394522066796958310664110951650423489011706410861509251276642554586176223883049822988237645458823818299432229138467568620917056112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G031082P01AtanPositive.hi) = N3.frac (1659101504640) 1099511627776 := root129_rup_cert (1659101504640 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082P01AtanValue.lo = N3.frac (829550752319) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G031082P01AtanValue.hi = N3.frac (12961730505) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659101504638 : Int) * 549755813888 = (829550752319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082P01AtanPositive.lo) = q11EdgeS001G031082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659101504640 : Int) * 8589934592 = (12961730505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082P01AtanPositive.hi) = q11EdgeS001G031082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082P01 : EV := ⟨⟨((-111087227805 : Rat) / 274877906944), ((-444348911217 : Rat) / 1099511627776)⟩, ⟨((1554381718141 : Rat) / 2199023255552), ((1554381718143 : Rat) / 2199023255552)⟩, ⟨((829550752319 : Rat) / 549755813888), ((12961730505 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS001G031082P01AtU_exact : edge q11EdgeS001G031082P01U q11EdgeS001G031082Y = q11EdgeS001G031082P01 := by
  refine q11Edge082_exact q11EdgeS001G031082P01U q11EdgeS001G031082Y q11EdgeS001G031082P01LogArgument q11EdgeS001G031082P01AtanArgument q11EdgeS001G031082P01LogValue q11EdgeS001G031082P01AtanValue q11EdgeS001G031082P01
    q11EdgeS001G031082P01LogArgument_exact q11EdgeS001G031082P01AtanArgument_exact q11EdgeS001G031082P01LogValue_exact q11EdgeS001G031082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P01U = N3.frac (202981733863060661767) (100301344510547102500) := rfl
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
  have hInt18 : (0 : Int) * 100301344510547102500 ≤ (202981733863060661767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202981733863060661767 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082P01LogValue.lo = N3.frac (1554381718141) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G031082P01LogValue.hi = N3.frac (1554381718143) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1554381718141 : Int) * (2199023255552 : Int) = (1554381718141 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.lo) = N3.frac (1554381718141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1554381718143 : Int) * (2199023255552 : Int) = (1554381718143 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.hi) = N3.frac (1554381718143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082P01AtanValue.lo = N3.frac (829550752319) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G031082P01AtanValue.hi = N3.frac (12961730505) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1554381718141 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644641537411 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.lo) - (1 : Rat)) = N3.frac (-644641537411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202981733863060661767 : Int) * (-644641537411 : Int) * (220564989141826013340190638080000 : Int) = (-130850456983833865143433947865237 : Int) * 100301344510547102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.lo) - (1 : Rat))) = N3.frac (-130850456983833865143433947865237) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (829550752319 : Int) * (172316397767051572922023936 : Int) = (32588180101204887164390625 : Int) * 40120537804218841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082P01AtanValue.lo) = N3.frac (32588180101204887164390625) (172316397767051572922023936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130850456983833865143433947865237 : Int) * 172316397767051572922023936 + (32588180101204887164390625 : Int) * 220564989141826013340190638080000) * (220564989141826013340190638080000 : Int) = (-89137586454291609573013947865237 : Int) * 220564989141826013340190638080000 * 172316397767051572922023936 := rfl
  have hBridge57 : ((q11EdgeS001G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P01AtanValue.lo)) = N3.frac (-89137586454291609573013947865237) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1554381718143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644641537409 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.hi) - (1 : Rat)) = N3.frac (-644641537409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100301344510547102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (202981733863060661767 : Int) * (-644641537409 : Int) * (220564989141826013340190638080000 : Int) = (-130850456983427901675707826541703 : Int) * 100301344510547102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.hi) - (1 : Rat))) = N3.frac (-130850456983427901675707826541703) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2692443715110180826906624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (12961730505 : Int) * (2692443715110180826906624 : Int) = (509190314081940176484375 : Int) * 40120537804218841 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082P01AtanValue.hi) = N3.frac (509190314081940176484375) (2692443715110180826906624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2692443715110180826906624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130850456983427901675707826541703 : Int) * 2692443715110180826906624 + (509190314081940176484375 : Int) * 220564989141826013340190638080000) * (220564989141826013340190638080000 : Int) = (-89137586453835362418107826541703 : Int) * 220564989141826013340190638080000 * 2692443715110180826906624 := rfl
  have hBridge77 : ((q11EdgeS001G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P01AtanValue.hi)) = N3.frac (-89137586453835362418107826541703) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220564989141826013340190638080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-444348911220 : Int) * 220564989141826013340190638080000 ≤ (-89137586454291609573013947865237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39415327783275358426337103577088 rfl
  have hInt80 : (-89137586454291609573013947865237 : Int) * 1099511627776 < ((-444348911220 : Int)+1) * 220564989141826013340190638080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181149661358550654913853534502911 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P01AtanValue.lo))) = N3.frac (-444348911220) 1099511627776 := root129_rdn_cert (-444348911220 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220564989141826013340190638080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-444348911217 : Int)-1) * 220564989141826013340190638080000 < (-89137586453835362418107826541703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99934401458621612651367704297471 rfl
  have hInt84 : (-89137586453835362418107826541703 : Int) * 1099511627776 ≤ (-444348911217 : Int) * 220564989141826013340190638080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120630587683204400688822933782528 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P01AtanValue.hi))) = N3.frac (-444348911217) 1099511627776 := root129_rup_cert (-444348911217 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082P01.g.lo = N3.frac (-111087227805) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-444348911220 : Int) * 274877906944 = (-111087227805 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P01AtanValue.lo))) = q11EdgeS001G031082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082P01.g.hi = N3.frac (-444348911217) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-444348911217 : Int) * 1099511627776 = (-444348911217 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P01AtanValue.hi))) = q11EdgeS001G031082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082P01.l.lo = N3.frac (1554381718141) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1554381718141 : Int) * 2199023255552 = (1554381718141 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.lo) = q11EdgeS001G031082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082P01.l.hi = N3.frac (1554381718143) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1554381718143 : Int) * 2199023255552 = (1554381718143 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P01LogValue.hi) = q11EdgeS001G031082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082P01.a.lo = N3.frac (829550752319) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (829550752319 : Int) * 549755813888 = (829550752319 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G031082P01AtanValue.lo = q11EdgeS001G031082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082P01.a.hi = N3.frac (12961730505) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (12961730505 : Int) * 8589934592 = (12961730505 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS001G031082P01AtanValue.hi = q11EdgeS001G031082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082P01_exact : edge (q11EdgeS001G031082X - pinnedEdge 1) q11EdgeS001G031082Y = q11EdgeS001G031082P01 := by
  rw [q11EdgeS001G031082P01U_exact]
  exact q11EdgeS001G031082P01AtU_exact

end Li2Lean.P0.Q11Data
end
