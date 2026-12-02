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
def q11EdgeS003G006082P07U : Rat := ((793324933487676400163 : Rat) / 630920692057970200625)
def q11EdgeS003G006082P07LogArgument : Rat := ((648769888356477139893791161933942506426569 : Rat) / 398060919666908062190768209160502750390625)
def q11EdgeS003G006082P07AtanArgument : Rat := ((793324933487676400163 : Rat) / 139303403631250000000)
theorem q11EdgeS003G006082P07U_exact : q11EdgeS003G006082X - pinnedEdge 7 = q11EdgeS003G006082P07U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630920692057970200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 32 - (36 : Int) * 5047365536463761605000) * (630920692057970200625 : Int) = (793324933487676400163 : Int) * 5047365536463761605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G006082X - pinnedEdge 7) = N3.frac (793324933487676400163) (630920692057970200625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082P07U = N3.frac (793324933487676400163) (630920692057970200625) := rfl
  have hInt9 : (630920692057970200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630920692057970200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (793324933487676400163 : Int) * 630920692057970200625 = (793324933487676400163 : Int) * 630920692057970200625 := rfl
  have hBridge12 : (q11EdgeS003G006082X - pinnedEdge 7) = q11EdgeS003G006082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082P07LogArgument_exact : q11EdgeS003G006082P07U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082P07LogArgument := by
  have hBridge1 : q11EdgeS003G006082P07U = N3.frac (793324933487676400163) (630920692057970200625) := rfl
  have hInt2 : (630920692057970200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630920692057970200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398060919666908062190768209160502750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (793324933487676400163 : Int) * (793324933487676400163 : Int) * (398060919666908062190768209160502750390625 : Int) = (629364450093226184207814599433942506426569 : Int) * 630920692057970200625 * 630920692057970200625 := rfl
  have hBridge6 : (q11EdgeS003G006082P07U * q11EdgeS003G006082P07U) = N3.frac (629364450093226184207814599433942506426569) (398060919666908062190768209160502750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07U ^ 2) = (q11EdgeS003G006082P07U * q11EdgeS003G006082P07U) := pow_two q11EdgeS003G006082P07U
  have hBridge8 : (q11EdgeS003G006082P07U ^ 2) = N3.frac (629364450093226184207814599433942506426569) (398060919666908062190768209160502750390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (398060919666908062190768209160502750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398060919666908062190768209160502750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((629364450093226184207814599433942506426569 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 398060919666908062190768209160502750390625) * (398060919666908062190768209160502750390625 : Int) = (648769888356477139893791161933942506426569 : Int) * 398060919666908062190768209160502750390625 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082P07U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (648769888356477139893791161933942506426569) (398060919666908062190768209160502750390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082P07LogArgument = N3.frac (648769888356477139893791161933942506426569) (398060919666908062190768209160502750390625) := rfl
  have hInt23 : (398060919666908062190768209160502750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (398060919666908062190768209160502750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (648769888356477139893791161933942506426569 : Int) * 398060919666908062190768209160502750390625 = (648769888356477139893791161933942506426569 : Int) * 398060919666908062190768209160502750390625 := rfl
  have hBridge26 : ((q11EdgeS003G006082P07U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082P07AtanArgument_exact : q11EdgeS003G006082P07U / q11EdgeS003G006082Y = q11EdgeS003G006082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G006082P07U = N3.frac (793324933487676400163) (630920692057970200625) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (630920692057970200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139303403631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (793324933487676400163 : Int) * 1009473107292752321 * (139303403631250000000 : Int) = (793324933487676400163 : Int) * 630920692057970200625 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082P07U / q11EdgeS003G006082Y) = N3.frac (793324933487676400163) (139303403631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082P07AtanArgument = N3.frac (793324933487676400163) (139303403631250000000) := rfl
  have hInt10 : (139303403631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139303403631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793324933487676400163 : Int) * 139303403631250000000 = (793324933487676400163 : Int) * 139303403631250000000 := rfl
  have hBridge13 : (q11EdgeS003G006082P07U / q11EdgeS003G006082Y) = q11EdgeS003G006082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082P07LogK : Int := 1
def q11EdgeS003G006082P07LogDown : Rat := ((448003057293 : Rat) / 549755813888)
def q11EdgeS003G006082P07LogUp : Rat := ((896006114587 : Rat) / 1099511627776)
def q11EdgeS003G006082P07LogY : Rat := ((-101752756595 : Rat) / 997758871181)
theorem q11EdgeS003G006082P07LogK_exact : logRed q11EdgeS003G006082P07LogArgument = q11EdgeS003G006082P07LogK := by
  have hBridge1 : q11EdgeS003G006082P07LogArgument = N3.frac (648769888356477139893791161933942506426569) (398060919666908062190768209160502750390625) := rfl
  have hInt2 : (398060919666908062190768209160502750390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-89953136434409905401062505126761274525721 : Int) * 648769888356477139893791161933942506426569 + (146607927074833141121472184212438124012770 : Int) * 398060919666908062190768209160502750390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082P07LogArgument.num = (648769888356477139893791161933942506426569 : Int) ∧ q11EdgeS003G006082P07LogArgument.den = (398060919666908062190768209160502750390625 : Nat) := N3.canonical hInt2 (-89953136434409905401062505126761274525721) (146607927074833141121472184212438124012770) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 648769888356477139893791161933942506426569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (648769888356477139893791161933942506426569 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 648769888356477139893791161933942506426569 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 398060919666908062190768209160502750390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (398060919666908062190768209160502750390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 398060919666908062190768209160502750390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (398060919666908062190768209160502750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398060919666908062190768209160502750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (648769888356477139893791161933942506426569 : Int) * 1 * (398060919666908062190768209160502750390625 : Int) = (648769888356477139893791161933942506426569 : Int) * 398060919666908062190768209160502750390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082P07LogArgument / pow2z (0 : Int)) = N3.frac (648769888356477139893791161933942506426569) (398060919666908062190768209160502750390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (398060919666908062190768209160502750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398060919666908062190768209160502750390624 rfl
  have hInt41 : (4 : Int) * 398060919666908062190768209160502750390625 < (648769888356477139893791161933942506426569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354065986401799170918300649159816517717206 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G006082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G006082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 648769888356477139893791161933942506426569 : Int) - (Nat.log2 398060919666908062190768209160502750390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G006082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G006082P07LogDown_exact : rdn (q11EdgeS003G006082P07LogArgument / pow2z q11EdgeS003G006082P07LogK) = q11EdgeS003G006082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P07LogArgument = N3.frac (648769888356477139893791161933942506426569) (398060919666908062190768209160502750390625) := rfl
  have hInt10 : (398060919666908062190768209160502750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (796121839333816124381536418321005500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648769888356477139893791161933942506426569 : Int) * 1 * (796121839333816124381536418321005500781250 : Int) = (648769888356477139893791161933942506426569 : Int) * 398060919666908062190768209160502750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P07LogArgument / pow2z q11EdgeS003G006082P07LogK) = N3.frac (648769888356477139893791161933942506426569) (796121839333816124381536418321005500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (796121839333816124381536418321005500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896006114586 : Int) * 796121839333816124381536418321005500781250 ≤ (648769888356477139893791161933942506426569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331637190297839796928648962533222184468044 rfl
  have hInt18 : (648769888356477139893791161933942506426569 : Int) * 1099511627776 < ((896006114586 : Int)+1) * 796121839333816124381536418321005500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464484649035976327452887455787783316313205 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082P07LogArgument / pow2z q11EdgeS003G006082P07LogK)) = N3.frac (896006114586) 1099511627776 := root129_rdn_cert (896006114586 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P07LogDown = N3.frac (448003057293) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896006114586 : Int) * 549755813888 = (448003057293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082P07LogArgument / pow2z q11EdgeS003G006082P07LogK)) = q11EdgeS003G006082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P07LogUp_exact : rup (q11EdgeS003G006082P07LogArgument / pow2z q11EdgeS003G006082P07LogK) = q11EdgeS003G006082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P07LogArgument = N3.frac (648769888356477139893791161933942506426569) (398060919666908062190768209160502750390625) := rfl
  have hInt10 : (398060919666908062190768209160502750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (796121839333816124381536418321005500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648769888356477139893791161933942506426569 : Int) * 1 * (796121839333816124381536418321005500781250 : Int) = (648769888356477139893791161933942506426569 : Int) * 398060919666908062190768209160502750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P07LogArgument / pow2z q11EdgeS003G006082P07LogK) = N3.frac (648769888356477139893791161933942506426569) (796121839333816124381536418321005500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (796121839333816124381536418321005500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896006114587 : Int)-1) * 796121839333816124381536418321005500781250 < (648769888356477139893791161933942506426569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331637190297839796928648962533222184468043 rfl
  have hInt18 : (648769888356477139893791161933942506426569 : Int) * 1099511627776 ≤ (896006114587 : Int) * 796121839333816124381536418321005500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464484649035976327452887455787783316313206 rfl
  have hBridge19 : (rup (q11EdgeS003G006082P07LogArgument / pow2z q11EdgeS003G006082P07LogK)) = N3.frac (896006114587) 1099511627776 := root129_rup_cert (896006114587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P07LogUp = N3.frac (896006114587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896006114587 : Int) * 1099511627776 = (896006114587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082P07LogArgument / pow2z q11EdgeS003G006082P07LogK)) = q11EdgeS003G006082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P07LogY_exact : logCoordinate q11EdgeS003G006082P07LogDown = q11EdgeS003G006082P07LogY := by
  have hBridge1 : q11EdgeS003G006082P07LogDown = N3.frac (448003057293) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((448003057293 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-101752756595 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082P07LogDown - (1 : Rat)) = N3.frac (-101752756595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((448003057293 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (997758871181 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082P07LogDown + (1 : Rat)) = N3.frac (997758871181) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101752756595 : Int) * 549755813888 * (997758871181 : Int) = (-101752756595 : Int) * 549755813888 * (997758871181 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082P07LogDown - (1 : Rat)) / (q11EdgeS003G006082P07LogDown + (1 : Rat))) = N3.frac (-101752756595) (997758871181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082P07LogDown = ((q11EdgeS003G006082P07LogDown - (1 : Rat)) / (q11EdgeS003G006082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082P07LogDown = N3.frac (-101752756595) (997758871181) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt23 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101752756595 : Int) * 997758871181 = (-101752756595 : Int) * 997758871181 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082P07LogDown = q11EdgeS003G006082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082P07LogH0 : Rat := ((97141226628153225873481980852297903732503417568903325005286164800161316251876827890664649737141107800596497880828231709124 : Rat) / 96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299)
def q11EdgeS003G006082P07LogH1 : Rat := ((32616737507423182384298228098318104327461083715228165280810683840110322080190054945145165674143073 : Rat) / 97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459)
def q11EdgeS003G006082P07LogH2 : Rat := ((98407733047966286044098831404829632591583254669112309260554063659168682144 : Rat) / 488381029394607671236815521611214500615783366740717293875023857742756775095)
def q11EdgeS003G006082P07LogH3 : Rat := ((98915905061360697425749792476540032742658969757279 : Rat) / 686808443941963779434198808568467973649897586494853)
def q11EdgeS003G006082P07LogH4 : Rat := ((11043933026496348719628596 : Rat) / 98556753737017951881141339)
def q11EdgeS003G006082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P07LogP1 : Rat := ((10353623474681315994025 : Rat) / 995522765020383352334761)
def q11EdgeS003G006082P07LogP2 : Rat := ((107197519055472007214361958969414273835700625 : Rat) / 991065575673829407552956433720733006709808927121)
def q11EdgeS003G006082P07LogP3 : Rat := ((1109882749720332666296808118029167462947366760786865170854188765625 : Rat) / 986628342211328628761243478002453536597542155031752108838432035843953081)
def q11EdgeS003G006082P07LogP4 : Rat := ((11491308091648284097736549923392239299668613474931402484710696870046257358436784625390625 : Rat) / 982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641)
def q11EdgeS003G006082P07LogP5 : Rat := ((118976677212485029581254930035341768286104298013506870548208995115167280954722347322421000056704100925791015625 : Rat) / 977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801)
def q11EdgeS003G006082P07LogP6 : Rat := ((1231839718126766601246881238061726413903638913165384674364113166866067301719902991767622219781503471240502927280850009819961181640625 : Rat) / 973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561)
theorem q11EdgeS003G006082P07LogH6_exact : hsum (q11EdgeS003G006082P07LogY ^ 2) 6 0 = q11EdgeS003G006082P07LogH6 := by
  have hBridge1 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt2 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge6 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge8 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082P07LogH5_exact : hsum (q11EdgeS003G006082P07LogY ^ 2) 5 1 = q11EdgeS003G006082P07LogH5 := by
  have hBridge1 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt2 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge6 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge8 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10353623474681315994025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 995522765020383352334761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH6)) = q11EdgeS003G006082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 5 0 q11EdgeS003G006082P07LogH6 q11EdgeS003G006082P07LogH5 q11EdgeS003G006082P07LogH6_exact hBridge32
theorem q11EdgeS003G006082P07LogH4_exact : hsum (q11EdgeS003G006082P07LogY ^ 2) 4 2 = q11EdgeS003G006082P07LogH4 := by
  have hBridge1 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt2 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge6 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge8 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P07LogH4 = N3.frac (11043933026496348719628596) (98556753737017951881141339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10950750415224216875682371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10353623474681315994025 : Int) * (1 : Int) * (10950750415224216875682371 : Int) = (10353623474681315994025 : Int) * 995522765020383352334761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH5) = N3.frac (10353623474681315994025) (10950750415224216875682371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10950750415224216875682371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98556753737017951881141339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10950750415224216875682371 + (10353623474681315994025 : Int) * 9) * (98556753737017951881141339 : Int) = (11043933026496348719628596 : Int) * 9 * 10950750415224216875682371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH5)) = N3.frac (11043933026496348719628596) (98556753737017951881141339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98556753737017951881141339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98556753737017951881141339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11043933026496348719628596 : Int) * 98556753737017951881141339 = (11043933026496348719628596 : Int) * 98556753737017951881141339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH5)) = q11EdgeS003G006082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 4 1 q11EdgeS003G006082P07LogH5 q11EdgeS003G006082P07LogH4 q11EdgeS003G006082P07LogH5_exact hBridge32
theorem q11EdgeS003G006082P07LogH3_exact : hsum (q11EdgeS003G006082P07LogY ^ 2) 3 3 = q11EdgeS003G006082P07LogH3 := by
  have hBridge1 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt2 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge6 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge8 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P07LogH3 = N3.frac (98915905061360697425749792476540032742658969757279) (686808443941963779434198808568467973649897586494853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P07LogH4 = N3.frac (11043933026496348719628596) (98556753737017951881141339) := rfl
  have hInt19 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98556753737017951881141339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98115491991709111347742686938352567664271083784979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10353623474681315994025 : Int) * (11043933026496348719628596 : Int) * (98115491991709111347742686938352567664271083784979 : Int) = (114344724235940868286729362598209296912555138900 : Int) * 995522765020383352334761 * 98556753737017951881141339 := rfl
  have hBridge23 : ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH4) = N3.frac (114344724235940868286729362598209296912555138900) (98115491991709111347742686938352567664271083784979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98115491991709111347742686938352567664271083784979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (686808443941963779434198808568467973649897586494853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98115491991709111347742686938352567664271083784979 + (114344724235940868286729362598209296912555138900 : Int) * 7) * (686808443941963779434198808568467973649897586494853 : Int) = (98915905061360697425749792476540032742658969757279 : Int) * 7 * 98115491991709111347742686938352567664271083784979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH4)) = N3.frac (98915905061360697425749792476540032742658969757279) (686808443941963779434198808568467973649897586494853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (686808443941963779434198808568467973649897586494853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (686808443941963779434198808568467973649897586494853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98915905061360697425749792476540032742658969757279 : Int) * 686808443941963779434198808568467973649897586494853 = (98915905061360697425749792476540032742658969757279 : Int) * 686808443941963779434198808568467973649897586494853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH4)) = q11EdgeS003G006082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 3 2 q11EdgeS003G006082P07LogH4 q11EdgeS003G006082P07LogH3 q11EdgeS003G006082P07LogH4_exact hBridge32
theorem q11EdgeS003G006082P07LogH2_exact : hsum (q11EdgeS003G006082P07LogY ^ 2) 2 4 = q11EdgeS003G006082P07LogH2 := by
  have hBridge1 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt2 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge6 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge8 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P07LogH2 = N3.frac (98407733047966286044098831404829632591583254669112309260554063659168682144) (488381029394607671236815521611214500615783366740717293875023857742756775095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P07LogH3 = N3.frac (98915905061360697425749792476540032742658969757279) (686808443941963779434198808568467973649897586494853) := rfl
  have hInt19 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (686808443941963779434198808568467973649897586494853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97676205878921534247363104322242900123156673348143458775004771548551355019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10353623474681315994025 : Int) * (98915905061360697425749792476540032742658969757279 : Int) * (97676205878921534247363104322242900123156673348143458775004771548551355019 : Int) = (146305433808950359347145416517346493685316264193770097109858422123465425 : Int) * 995522765020383352334761 * 686808443941963779434198808568467973649897586494853 := rfl
  have hBridge23 : ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH3) = N3.frac (146305433808950359347145416517346493685316264193770097109858422123465425) (97676205878921534247363104322242900123156673348143458775004771548551355019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97676205878921534247363104322242900123156673348143458775004771548551355019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (488381029394607671236815521611214500615783366740717293875023857742756775095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97676205878921534247363104322242900123156673348143458775004771548551355019 + (146305433808950359347145416517346493685316264193770097109858422123465425 : Int) * 5) * (488381029394607671236815521611214500615783366740717293875023857742756775095 : Int) = (98407733047966286044098831404829632591583254669112309260554063659168682144 : Int) * 5 * 97676205878921534247363104322242900123156673348143458775004771548551355019 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH3)) = N3.frac (98407733047966286044098831404829632591583254669112309260554063659168682144) (488381029394607671236815521611214500615783366740717293875023857742756775095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488381029394607671236815521611214500615783366740717293875023857742756775095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488381029394607671236815521611214500615783366740717293875023857742756775095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98407733047966286044098831404829632591583254669112309260554063659168682144 : Int) * 488381029394607671236815521611214500615783366740717293875023857742756775095 = (98407733047966286044098831404829632591583254669112309260554063659168682144 : Int) * 488381029394607671236815521611214500615783366740717293875023857742756775095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH3)) = q11EdgeS003G006082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 2 3 q11EdgeS003G006082P07LogH3 q11EdgeS003G006082P07LogH2 q11EdgeS003G006082P07LogH3_exact hBridge32
theorem q11EdgeS003G006082P07LogH1_exact : hsum (q11EdgeS003G006082P07LogY ^ 2) 1 5 = q11EdgeS003G006082P07LogH1 := by
  have hBridge1 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt2 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge6 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge8 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P07LogH1 = N3.frac (32616737507423182384298228098318104327461083715228165280810683840110322080190054945145165674143073) (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P07LogH2 = N3.frac (98407733047966286044098831404829632591583254669112309260554063659168682144) (488381029394607671236815521611214500615783366740717293875023857742756775095) := rfl
  have hInt19 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488381029394607671236815521611214500615783366740717293875023857742756775095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10353623474681315994025 : Int) * (98407733047966286044098831404829632591583254669112309260554063659168682144 : Int) * (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 : Int) = (203775322995119213921620450637967032254986845736470277981170222239175361475192537547217725637920 : Int) * 995522765020383352334761 * 488381029394607671236815521611214500615783366740717293875023857742756775095 := rfl
  have hBridge23 : ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH2) = N3.frac (203775322995119213921620450637967032254986845736470277981170222239175361475192537547217725637920) (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 + (203775322995119213921620450637967032254986845736470277981170222239175361475192537547217725637920 : Int) * 3) * (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 : Int) = (32616737507423182384298228098318104327461083715228165280810683840110322080190054945145165674143073 : Int) * 3 * 97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH2)) = N3.frac (32616737507423182384298228098318104327461083715228165280810683840110322080190054945145165674143073) (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32616737507423182384298228098318104327461083715228165280810683840110322080190054945145165674143073 : Int) * 97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 = (32616737507423182384298228098318104327461083715228165280810683840110322080190054945145165674143073 : Int) * 97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH2)) = q11EdgeS003G006082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 1 4 q11EdgeS003G006082P07LogH2 q11EdgeS003G006082P07LogH1 q11EdgeS003G006082P07LogH2_exact hBridge32
theorem q11EdgeS003G006082P07LogH0_exact : hsum (q11EdgeS003G006082P07LogY ^ 2) 0 6 = q11EdgeS003G006082P07LogH0 := by
  have hBridge1 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt2 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge6 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge8 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P07LogH0 = N3.frac (97141226628153225873481980852297903732503417568903325005286164800161316251876827890664649737141107800596497880828231709124) (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P07LogH1 = N3.frac (32616737507423182384298228098318104327461083715228165280810683840110322080190054945145165674143073) (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459) := rfl
  have hInt19 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10353623474681315994025 : Int) * (32616737507423182384298228098318104327461083715228165280810683840110322080190054945145165674143073 : Int) * (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 : Int) = (337701419124375215322575949777839721712833843855983265673297715414931217757521031515132362707297700846497699021063138825 : Int) * 995522765020383352334761 * 97238886553284189511129822943040411885618290608475085008488540853613440156144587222793843845515459 := rfl
  have hBridge23 : ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH1) = N3.frac (337701419124375215322575949777839721712833843855983265673297715414931217757521031515132362707297700846497699021063138825) (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 + (337701419124375215322575949777839721712833843855983265673297715414931217757521031515132362707297700846497699021063138825 : Int) * 1) * (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 : Int) = (97141226628153225873481980852297903732503417568903325005286164800161316251876827890664649737141107800596497880828231709124 : Int) * 1 * 96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH1)) = N3.frac (97141226628153225873481980852297903732503417568903325005286164800161316251876827890664649737141107800596497880828231709124) (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97141226628153225873481980852297903732503417568903325005286164800161316251876827890664649737141107800596497880828231709124 : Int) * 96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 = (97141226628153225873481980852297903732503417568903325005286164800161316251876827890664649737141107800596497880828231709124 : Int) * 96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P07LogY ^ 2) * q11EdgeS003G006082P07LogH1)) = q11EdgeS003G006082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 0 5 q11EdgeS003G006082P07LogH1 q11EdgeS003G006082P07LogH0 q11EdgeS003G006082P07LogH1_exact hBridge32
theorem q11EdgeS003G006082P07LogP0_exact : (q11EdgeS003G006082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P07LogP0 := by
  have hBridge1 : q11EdgeS003G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082P07LogP1_exact : (q11EdgeS003G006082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P07LogP1 := by
  have hBridge1 : q11EdgeS003G006082P07LogP1 = N3.frac (10353623474681315994025) (995522765020383352334761) := rfl
  have hBridge2 : q11EdgeS003G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt4 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge8 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge10 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10353623474681315994025 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 1 * 995522765020383352334761 := rfl
  have hBridge15 : (q11EdgeS003G006082P07LogP0 * (q11EdgeS003G006082P07LogY ^ 2)) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10353623474681315994025 : Int) * 995522765020383352334761 = (10353623474681315994025 : Int) * 995522765020383352334761 := rfl
  have hBridge19 : (q11EdgeS003G006082P07LogP0 * (q11EdgeS003G006082P07LogY ^ 2)) = q11EdgeS003G006082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 0 q11EdgeS003G006082P07LogP0 q11EdgeS003G006082P07LogP1 q11EdgeS003G006082P07LogP0_exact hBridge19
theorem q11EdgeS003G006082P07LogP2_exact : (q11EdgeS003G006082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P07LogP2 := by
  have hBridge1 : q11EdgeS003G006082P07LogP2 = N3.frac (107197519055472007214361958969414273835700625) (991065575673829407552956433720733006709808927121) := rfl
  have hBridge2 : q11EdgeS003G006082P07LogP1 = N3.frac (10353623474681315994025) (995522765020383352334761) := rfl
  have hBridge3 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt4 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge8 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge10 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge9.trans hBridge8
  have hInt11 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (991065575673829407552956433720733006709808927121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10353623474681315994025 : Int) * (10353623474681315994025 : Int) * (991065575673829407552956433720733006709808927121 : Int) = (107197519055472007214361958969414273835700625 : Int) * 995522765020383352334761 * 995522765020383352334761 := rfl
  have hBridge15 : (q11EdgeS003G006082P07LogP1 * (q11EdgeS003G006082P07LogY ^ 2)) = N3.frac (107197519055472007214361958969414273835700625) (991065575673829407552956433720733006709808927121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (991065575673829407552956433720733006709808927121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (991065575673829407552956433720733006709808927121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107197519055472007214361958969414273835700625 : Int) * 991065575673829407552956433720733006709808927121 = (107197519055472007214361958969414273835700625 : Int) * 991065575673829407552956433720733006709808927121 := rfl
  have hBridge19 : (q11EdgeS003G006082P07LogP1 * (q11EdgeS003G006082P07LogY ^ 2)) = q11EdgeS003G006082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 1 q11EdgeS003G006082P07LogP1 q11EdgeS003G006082P07LogP2 q11EdgeS003G006082P07LogP1_exact hBridge19
theorem q11EdgeS003G006082P07LogP3_exact : (q11EdgeS003G006082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P07LogP3 := by
  have hBridge1 : q11EdgeS003G006082P07LogP3 = N3.frac (1109882749720332666296808118029167462947366760786865170854188765625) (986628342211328628761243478002453536597542155031752108838432035843953081) := rfl
  have hBridge2 : q11EdgeS003G006082P07LogP2 = N3.frac (107197519055472007214361958969414273835700625) (991065575673829407552956433720733006709808927121) := rfl
  have hBridge3 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt4 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge8 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge10 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge9.trans hBridge8
  have hInt11 : (991065575673829407552956433720733006709808927121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (986628342211328628761243478002453536597542155031752108838432035843953081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107197519055472007214361958969414273835700625 : Int) * (10353623474681315994025 : Int) * (986628342211328628761243478002453536597542155031752108838432035843953081 : Int) = (1109882749720332666296808118029167462947366760786865170854188765625 : Int) * 991065575673829407552956433720733006709808927121 * 995522765020383352334761 := rfl
  have hBridge15 : (q11EdgeS003G006082P07LogP2 * (q11EdgeS003G006082P07LogY ^ 2)) = N3.frac (1109882749720332666296808118029167462947366760786865170854188765625) (986628342211328628761243478002453536597542155031752108838432035843953081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (986628342211328628761243478002453536597542155031752108838432035843953081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (986628342211328628761243478002453536597542155031752108838432035843953081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1109882749720332666296808118029167462947366760786865170854188765625 : Int) * 986628342211328628761243478002453536597542155031752108838432035843953081 = (1109882749720332666296808118029167462947366760786865170854188765625 : Int) * 986628342211328628761243478002453536597542155031752108838432035843953081 := rfl
  have hBridge19 : (q11EdgeS003G006082P07LogP2 * (q11EdgeS003G006082P07LogY ^ 2)) = q11EdgeS003G006082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 2 q11EdgeS003G006082P07LogP2 q11EdgeS003G006082P07LogP3 q11EdgeS003G006082P07LogP2_exact hBridge19
theorem q11EdgeS003G006082P07LogP4_exact : (q11EdgeS003G006082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P07LogP4 := by
  have hBridge1 : q11EdgeS003G006082P07LogP4 = N3.frac (11491308091648284097736549923392239299668613474931402484710696870046257358436784625390625) (982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641) := rfl
  have hBridge2 : q11EdgeS003G006082P07LogP3 = N3.frac (1109882749720332666296808118029167462947366760786865170854188765625) (986628342211328628761243478002453536597542155031752108838432035843953081) := rfl
  have hBridge3 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt4 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge8 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge10 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge9.trans hBridge8
  have hInt11 : (986628342211328628761243478002453536597542155031752108838432035843953081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109882749720332666296808118029167462947366760786865170854188765625 : Int) * (10353623474681315994025 : Int) * (982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641 : Int) = (11491308091648284097736549923392239299668613474931402484710696870046257358436784625390625 : Int) * 986628342211328628761243478002453536597542155031752108838432035843953081 * 995522765020383352334761 := rfl
  have hBridge15 : (q11EdgeS003G006082P07LogP3 * (q11EdgeS003G006082P07LogY ^ 2)) = N3.frac (11491308091648284097736549923392239299668613474931402484710696870046257358436784625390625) (982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11491308091648284097736549923392239299668613474931402484710696870046257358436784625390625 : Int) * 982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641 = (11491308091648284097736549923392239299668613474931402484710696870046257358436784625390625 : Int) * 982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641 := rfl
  have hBridge19 : (q11EdgeS003G006082P07LogP3 * (q11EdgeS003G006082P07LogY ^ 2)) = q11EdgeS003G006082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 3 q11EdgeS003G006082P07LogP3 q11EdgeS003G006082P07LogP4 q11EdgeS003G006082P07LogP3_exact hBridge19
theorem q11EdgeS003G006082P07LogP5_exact : (q11EdgeS003G006082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P07LogP5 := by
  have hBridge1 : q11EdgeS003G006082P07LogP5 = N3.frac (118976677212485029581254930035341768286104298013506870548208995115167280954722347322421000056704100925791015625) (977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801) := rfl
  have hBridge2 : q11EdgeS003G006082P07LogP4 = N3.frac (11491308091648284097736549923392239299668613474931402484710696870046257358436784625390625) (982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641) := rfl
  have hBridge3 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt4 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge8 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge10 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge9.trans hBridge8
  have hInt11 : (982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11491308091648284097736549923392239299668613474931402484710696870046257358436784625390625 : Int) * (10353623474681315994025 : Int) * (977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801 : Int) = (118976677212485029581254930035341768286104298013506870548208995115167280954722347322421000056704100925791015625 : Int) * 982210975285698883950806292353943554400184753620960454631197382359731718748935224472665089348641 * 995522765020383352334761 := rfl
  have hBridge15 : (q11EdgeS003G006082P07LogP4 * (q11EdgeS003G006082P07LogY ^ 2)) = N3.frac (118976677212485029581254930035341768286104298013506870548208995115167280954722347322421000056704100925791015625) (977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118976677212485029581254930035341768286104298013506870548208995115167280954722347322421000056704100925791015625 : Int) * 977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801 = (118976677212485029581254930035341768286104298013506870548208995115167280954722347322421000056704100925791015625 : Int) * 977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801 := rfl
  have hBridge19 : (q11EdgeS003G006082P07LogP4 * (q11EdgeS003G006082P07LogY ^ 2)) = q11EdgeS003G006082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 4 q11EdgeS003G006082P07LogP4 q11EdgeS003G006082P07LogP5 q11EdgeS003G006082P07LogP4_exact hBridge19
theorem q11EdgeS003G006082P07LogP6_exact : (q11EdgeS003G006082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P07LogP6 := by
  have hBridge1 : q11EdgeS003G006082P07LogP6 = N3.frac (1231839718126766601246881238061726413903638913165384674364113166866067301719902991767622219781503471240502927280850009819961181640625) (973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561) := rfl
  have hBridge2 : q11EdgeS003G006082P07LogP5 = N3.frac (118976677212485029581254930035341768286104298013506870548208995115167280954722347322421000056704100925791015625) (977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801) := rfl
  have hBridge3 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hInt4 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge8 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge10 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge9.trans hBridge8
  have hInt11 : (977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118976677212485029581254930035341768286104298013506870548208995115167280954722347322421000056704100925791015625 : Int) * (10353623474681315994025 : Int) * (973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561 : Int) = (1231839718126766601246881238061726413903638913165384674364113166866067301719902991767622219781503471240502927280850009819961181640625 : Int) * 977813385949786370284438433358788525361521047727750926662756233179256414486053604637873912873068788886363638200072409801 * 995522765020383352334761 := rfl
  have hBridge15 : (q11EdgeS003G006082P07LogP5 * (q11EdgeS003G006082P07LogY ^ 2)) = N3.frac (1231839718126766601246881238061726413903638913165384674364113166866067301719902991767622219781503471240502927280850009819961181640625) (973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1231839718126766601246881238061726413903638913165384674364113166866067301719902991767622219781503471240502927280850009819961181640625 : Int) * 973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561 = (1231839718126766601246881238061726413903638913165384674364113166866067301719902991767622219781503471240502927280850009819961181640625 : Int) * 973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561 := rfl
  have hBridge19 : (q11EdgeS003G006082P07LogP5 * (q11EdgeS003G006082P07LogY ^ 2)) = q11EdgeS003G006082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07LogY ^ 2) 5 q11EdgeS003G006082P07LogP5 q11EdgeS003G006082P07LogP6 q11EdgeS003G006082P07LogP5_exact hBridge19
def q11EdgeS003G006082P07LogPositive : QI := ⟨((268540889475 : Rat) / 549755813888), ((537081778953 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082P07LogPositive_exact : logPos q11EdgeS003G006082P07LogArgument q11EdgeS003G006082P07LogK = q11EdgeS003G006082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082P07LogArgument q11EdgeS003G006082P07LogK q11EdgeS003G006082P07LogDown q11EdgeS003G006082P07LogUp q11EdgeS003G006082P07LogY q11EdgeS003G006082P07LogH0 q11EdgeS003G006082P07LogP6 q11EdgeS003G006082P07LogPositive
    q11EdgeS003G006082P07LogDown_exact q11EdgeS003G006082P07LogUp_exact q11EdgeS003G006082P07LogY_exact q11EdgeS003G006082P07LogH0_exact q11EdgeS003G006082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P07LogDown = N3.frac (448003057293) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082P07LogUp = N3.frac (896006114587) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082P07LogY = N3.frac (-101752756595) (997758871181) := rfl
  have hBridge7 : q11EdgeS003G006082P07LogH0 = N3.frac (97141226628153225873481980852297903732503417568903325005286164800161316251876827890664649737141107800596497880828231709124) (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299) := rfl
  have hBridge8 : q11EdgeS003G006082P07LogP6 = N3.frac (1231839718126766601246881238061726413903638913165384674364113166866067301719902991767622219781503471240502927280850009819961181640625) (973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (448003057293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448003057292 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (997758871181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997758871180 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101752756595 : Int) * 1 < (0 : Int) * 997758871181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101752756594 rfl
  have hBridge16 : q11EdgeS003G006082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082P07LogY) = N3.frac (101752756595) (997758871181) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101752756595) (997758871181))
  have hInt18 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101752756595 : Int) * (97141226628153225873481980852297903732503417568903325005286164800161316251876827890664649737141107800596497880828231709124 : Int) * (96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 : Int) = (-9884387588434207766668468262782319244922162237894266670349060215231871229312040580279507377474249873202751244677348378102755212672780 : Int) * 997758871181 * 96803525209028850658159404902520064010790583725047341739612867084746385034119306859149517374433810099750000181807168570299 := rfl
  have hBridge22 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0) = N3.frac (-9884387588434207766668468262782319244922162237894266670349060215231871229312040580279507377474249873202751244677348378102755212672780) (96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9884387588434207766668468262782319244922162237894266670349060215231871229312040580279507377474249873202751244677348378102755212672780 : Int) * (96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 : Int) = (-19768775176868415533336936525564638489844324475788533340698120430463742458624081160559014754948499746405502489354696756205510425345560 : Int) * 1 * 96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) = N3.frac (-19768775176868415533336936525564638489844324475788533340698120430463742458624081160559014754948499746405502489354696756205510425345560) (96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (971253891334336640955297346487388186234378071745481009273710083998254706075439791324323619144851453237962499211916717585316011831376285497431905979378684541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101752756595 : Int) * (1231839718126766601246881238061726413903638913165384674364113166866067301719902991767622219781503471240502927280850009819961181640625 : Int) * (971253891334336640955297346487388186234378071745481009273710083998254706075439791324323619144851453237962499211916717585316011831376285497431905979378684541 : Int) = (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875 : Int) * 997758871181 * 973435485654674593268338122453855873630443681235253786052411002540480859944779940397361247748734941987242401287781527479125320006956472929392561 := rfl
  have hBridge32 : ((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) = N3.frac (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875) (971253891334336640955297346487388186234378071745481009273710083998254706075439791324323619144851453237962499211916717585316011831376285497431905979378684541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (997758871181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101752756595 : Int) * (-101752756595 : Int) * (995522765020383352334761 : Int) = (10353623474681315994025 : Int) * 997758871181 * 997758871181 := rfl
  have hBridge37 : (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) = N3.frac (10353623474681315994025) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082P07LogY ^ 2) = (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogY) := pow_two q11EdgeS003G006082P07LogY
  have hBridge39 : (q11EdgeS003G006082P07LogY ^ 2) = N3.frac (10353623474681315994025) (995522765020383352334761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 995522765020383352334761 - (10353623474681315994025 : Int) * 1) * (995522765020383352334761 : Int) = (985169141545702036340736 : Int) * 1 * 995522765020383352334761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2)) = N3.frac (985169141545702036340736) (995522765020383352334761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (971253891334336640955297346487388186234378071745481009273710083998254706075439791324323619144851453237962499211916717585316011831376285497431905979378684541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (995522765020383352334761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (961152668697816754784310456993664775362164986788666489445082305820039128476772993896572646515686010182451806005671943493537321287334691591338174404431446016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (985169141545702036340736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875 : Int) * 995522765020383352334761 * (961152668697816754784310456993664775362164986788666489445082305820039128476772993896572646515686010182451806005671943493537321287334691591338174404431446016 : Int) = (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875 : Int) * 971253891334336640955297346487388186234378071745481009273710083998254706075439791324323619144851453237962499211916717585316011831376285497431905979378684541 * (985169141545702036340736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))) = N3.frac (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875) (961152668697816754784310456993664775362164986788666489445082305820039128476772993896572646515686010182451806005671943493537321287334691591338174404431446016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (961152668697816754784310456993664775362164986788666489445082305820039128476772993896572646515686010182451806005671943493537321287334691591338174404431446016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875 : Int) * (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) = (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875 : Int) * 1 * 961152668697816754784310456993664775362164986788666489445082305820039128476772993896572646515686010182451806005671943493537321287334691591338174404431446016 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2)))) = N3.frac (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875) (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G006082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G006082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G006082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G006082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((896006114587 : Int) * 549755813888 - (448003057293 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G006082P07LogUp - q11EdgeS003G006082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896006114586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (448003057293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (896006114586 : Int) = (1 : Int) * 1099511627776 * (448003057293 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082P07LogUp - q11EdgeS003G006082P07LogDown) / q11EdgeS003G006082P07LogDown) = N3.frac (1) (896006114586) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19768775176868415533336936525564638489844324475788533340698120430463742458624081160559014754948499746405502489354696756205510425345560 : Int) * 480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 - (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875 : Int) * 96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119) * (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) = (-98361551870859892940476820734580887775502973385382805754032546004768514268023124866669865654730621751817707398671204937982269919490957308356003340058897795 : Int) * 96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 * 480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))))) = N3.frac (-98361551870859892940476820734580887775502973385382805754032546004768514268023124866669865654730621751817707398671204937982269919490957308356003340058897795) (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-98361551870859892940476820734580887775502973385382805754032546004768514268023124866669865654730621751817707398671204937982269919490957308356003340058897795 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008) * (229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 : Int) = (111936845458469175893191564862865394424180623713845513671321165027300466828041142511415596068646708314139058574921453213509711716788433047310763831379929281064489034508193 : Int) * 480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))))) + ((q11EdgeS003G006082P07LogK : Rat) * L2.lo)) = N3.frac (111936845458469175893191564862865394424180623713845513671321165027300466828041142511415596068646708314139058574921453213509711716788433047310763831379929281064489034508193) (229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (160192111449636125797385076165610795893694164464777748240847050970006521412795498982762107752614335030408634334278657248922886881222448598556362400738574336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19768775176868415533336936525564638489844324475788533340698120430463742458624081160559014754948499746405502489354696756205510425345560 : Int) * 480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 + (125343087002606291331049330119367097379419194116087727750114943471157565116793713988343152531340916792282477064993316253913869887827098388671875 : Int) * 96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119) * (160192111449636125797385076165610795893694164464777748240847050970006521412795498982762107752614335030408634334278657248922886881222448598556362400738574336 : Int) = (-32787183956869735588823869383972929705088079730207989121933456849756094793693603245478759408917978482251675188362213327950761095661043189526783047760518015 : Int) * 96586576038902103101946956742697136409610276220887305769900879094419543395313271782263173017216025274127477191704465285315311883653119 * 480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))))) = N3.frac (-32787183956869735588823869383972929705088079730207989121933456849756094793693603245478759408917978482251675188362213327950761095661043189526783047760518015) (160192111449636125797385076165610795893694164464777748240847050970006521412795498982762107752614335030408634334278657248922886881222448598556362400738574336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (160192111449636125797385076165610795893694164464777748240847050970006521412795498982762107752614335030408634334278657248922886881222448598556362400738574336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896006114586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32787183956869735588823869383972929705088079730207989121933456849756094793693603245478759408917978482251675188362213327950761095661043189526783047760518015 : Int) * 896006114586 + (1 : Int) * 160192111449636125797385076165610795893694164464777748240847050970006521412795498982762107752614335030408634334278657248922886881222448598556362400738574336) * (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) = (-98361551870072852910704721032315094785552257436814348622884184754833341186741018822514825876719731052768268427606899281502892934307449150203518044306657917 : Int) * 160192111449636125797385076165610795893694164464777748240847050970006521412795498982762107752614335030408634334278657248922886881222448598556362400738574336 * 896006114586 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))))) + ((q11EdgeS003G006082P07LogUp - q11EdgeS003G006082P07LogDown) / q11EdgeS003G006082P07LogDown)) = N3.frac (-98361551870072852910704721032315094785552257436814348622884184754833341186741018822514825876719731052768268427606899281502892934307449150203518044306657917) (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-98361551870072852910704721032315094785552257436814348622884184754833341186741018822514825876719731052768268427606899281502892934307449150203518044306657917 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008) * (229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 : Int) = (111936845458844465824609352432204527385140473632718961813768371402102820842440025948126458868410043158727207309167778068155728261219329868284758065653795564383804509591647 : Int) * 480576334348908377392155228496832387681082493394333244722541152910019564238386496948286323257843005091225903002835971746768660643667345795669087202215723008 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))))) + ((q11EdgeS003G006082P07LogUp - q11EdgeS003G006082P07LogDown) / q11EdgeS003G006082P07LogDown)) + ((q11EdgeS003G006082P07LogK : Rat) * L2.hi)) = N3.frac (111936845458844465824609352432204527385140473632718961813768371402102820842440025948126458868410043158727207309167778068155728261219329868284758065653795564383804509591647) (229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (537081778950 : Int) * 229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 ≤ (111936845458469175893191564862865394424180623713845513671321165027300466828041142511415596068646708314139058574921453213509711716788433047310763831379929281064489034508193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220811193181962350838172728492100290509268342761180656592105652497614199450019073981962004258626670446623764095285115208757509891776789052966096938181752361805921038368768 rfl
  have hInt115 : (111936845458469175893191564862865394424180623713845513671321165027300466828041142511415596068646708314139058574921453213509711716788433047310763831379929281064489034508193 : Int) * 1099511627776 < ((537081778950 : Int)+1) * 229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8345460388645968154516036316951408023352322500246862597033309728309130970659301714356776286533148723005286637726117046591010694078383006888928926522247638194078961631231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))))) + ((q11EdgeS003G006082P07LogK : Rat) * L2.lo))) = N3.frac (537081778950) 1099511627776 := root129_rdn_cert (537081778950 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((537081778953 : Int)-1) * 229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 < (111936845458844465824609352432204527385140473632718961813768371402102820842440025948126458868410043158727207309167778068155728261219329868284758065653795564383804509591647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175133529421860726737443749355456137125233523486377019516567940694092008263508155018513485703562431216936340106790897739502459896686503224153451758157506752881198022787071 rfl
  have hInt119 : (111936845458844465824609352432204527385140473632718961813768371402102820842440025948126458868410043158727207309167778068155728261219329868284758065653795564383804509591647 : Int) * 1099511627776 ≤ (537081778953 : Int) * 229156653570608318992688764809051698532620665261427519189138962225923330420678375696318780545159819169629050733011232255348520585855172059855025864704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54023124148747592255245015453595561407387141775050499672571021531831322157170220677805294841597387952692710626220334515846060689168668835701574106546493247118801977212928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))))) + ((q11EdgeS003G006082P07LogUp - q11EdgeS003G006082P07LogDown) / q11EdgeS003G006082P07LogDown)) + ((q11EdgeS003G006082P07LogK : Rat) * L2.hi))) = N3.frac (537081778953) 1099511627776 := root129_rup_cert (537081778953 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082P07LogPositive.lo = N3.frac (268540889475) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G006082P07LogPositive.hi = N3.frac (537081778953) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (537081778950 : Int) * 549755813888 = (268540889475 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))))) + ((q11EdgeS003G006082P07LogK : Rat) * L2.lo))) = q11EdgeS003G006082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (537081778953 : Int) * 1099511627776 = (537081778953 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082P07LogY * q11EdgeS003G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P07LogY) * q11EdgeS003G006082P07LogP6) / ((1 : Rat) - (q11EdgeS003G006082P07LogY ^ 2))))) + ((q11EdgeS003G006082P07LogUp - q11EdgeS003G006082P07LogDown) / q11EdgeS003G006082P07LogDown)) + ((q11EdgeS003G006082P07LogK : Rat) * L2.hi))) = q11EdgeS003G006082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082P07LogValue : QI := ⟨((268540889475 : Rat) / 549755813888), ((537081778953 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082P07LogValue_exact : logI q11EdgeS003G006082P07LogArgument = q11EdgeS003G006082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082P07LogArgument q11EdgeS003G006082P07LogK q11EdgeS003G006082P07LogPositive q11EdgeS003G006082P07LogValue q11EdgeS003G006082P07LogK_exact q11EdgeS003G006082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P07LogArgument = N3.frac (648769888356477139893791161933942506426569) (398060919666908062190768209160502750390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (398060919666908062190768209160502750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398060919666908062190768209160502750390624 rfl
  have hInt7 : (0 : Int) * 398060919666908062190768209160502750390625 < (648769888356477139893791161933942506426569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648769888356477139893791161933942506426568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P07LogPositive.lo = N3.frac (268540889475) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G006082P07LogPositive.hi = N3.frac (537081778953) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G006082P07LogValue.lo = N3.frac (268540889475) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G006082P07LogValue.hi = N3.frac (537081778953) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (268540889475 : Int) * 549755813888 = (268540889475 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G006082P07LogPositive.lo = q11EdgeS003G006082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (537081778953 : Int) * 1099511627776 = (537081778953 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G006082P07LogPositive.hi = q11EdgeS003G006082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082P07AtanMagnitude : Rat := ((793324933487676400163 : Rat) / 139303403631250000000)
def q11EdgeS003G006082P07AtanReduced : Rat := ((139303403631250000000 : Rat) / 793324933487676400163)
def q11EdgeS003G006082P07AtanRatio : Rat := ((-236111318962676400163 : Rat) / 3312603137581955600652)
def q11EdgeS003G006082P07AtanDown : Rat := ((-78369526885 : Rat) / 1099511627776)
def q11EdgeS003G006082P07AtanUp : Rat := ((-19592381721 : Rat) / 274877906944)
def q11EdgeS003G006082P07AtanIndex : Nat := 1
theorem q11EdgeS003G006082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082P07AtanArgument = q11EdgeS003G006082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082P07AtanArgument = N3.frac (793324933487676400163) (139303403631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (139303403631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139303403631249999999 rfl
  have hInt5 : (0 : Int) * 139303403631250000000 ≤ (793324933487676400163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793324933487676400163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082P07AtanMagnitude = N3.frac (793324933487676400163) (139303403631250000000) := rfl
  have hInt8 : (139303403631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139303403631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (793324933487676400163 : Int) * 139303403631250000000 = (793324933487676400163 : Int) * 139303403631250000000 := rfl
  have hBridge11 : q11EdgeS003G006082P07AtanArgument = q11EdgeS003G006082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082P07AtanMagnitude = q11EdgeS003G006082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G006082P07AtanMagnitude = N3.frac (793324933487676400163) (139303403631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (139303403631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139303403631249999999 rfl
  have hInt5 : (1 : Int) * 139303403631250000000 < (793324933487676400163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654021529856426400162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (139303403631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 139303403631250000000 * (793324933487676400163 : Int) = (139303403631250000000 : Int) * 1 * (793324933487676400163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082P07AtanMagnitude) = N3.frac (139303403631250000000) (793324933487676400163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082P07AtanReduced = N3.frac (139303403631250000000) (793324933487676400163) := rfl
  have hInt14 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (139303403631250000000 : Int) * 793324933487676400163 = (139303403631250000000 : Int) * 793324933487676400163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082P07AtanMagnitude) = q11EdgeS003G006082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082P07AtanIndex_exact : atIdx q11EdgeS003G006082P07AtanReduced = q11EdgeS003G006082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G006082P07AtanReduced = N3.frac (139303403631250000000) (793324933487676400163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (793324933487676400163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793324933487676400162 rfl
  have hInt12 : (1 : Int) * 793324933487676400163 ≤ (139303403631250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321102295562323599837 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G006082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (793324933487676400163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793324933487676400162 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (139303403631250000000 : Int) * 8 < (3 : Int) * 793324933487676400163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265547571413029200488 rfl
  have hBridge25 : q11EdgeS003G006082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G006082P07AtanIndex]
theorem q11EdgeS003G006082P07AtanRatio_exact : (q11EdgeS003G006082P07AtanReduced - (q11EdgeS003G006082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082P07AtanReduced * ((q11EdgeS003G006082P07AtanIndex : Rat) / 4)) = q11EdgeS003G006082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G006082P07AtanReduced = N3.frac (139303403631250000000) (793324933487676400163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G006082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G006082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G006082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3173299733950705600652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((139303403631250000000 : Int) * 4 - (1 : Int) * 793324933487676400163) * (3173299733950705600652 : Int) = (-236111318962676400163 : Int) * 793324933487676400163 * 4 := rfl
  have hBridge16 : (q11EdgeS003G006082P07AtanReduced - ((q11EdgeS003G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-236111318962676400163) (3173299733950705600652) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139303403631250000000 : Int) * (1 : Int) * (793324933487676400163 : Int) = (34825850907812500000 : Int) * 793324933487676400163 * 4 := rfl
  have hBridge22 : (q11EdgeS003G006082P07AtanReduced * ((q11EdgeS003G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (34825850907812500000) (793324933487676400163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 793324933487676400163 + (34825850907812500000 : Int) * 1) * (793324933487676400163 : Int) = (828150784395488900163 : Int) * 1 * 793324933487676400163 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082P07AtanReduced * ((q11EdgeS003G006082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (828150784395488900163) (793324933487676400163) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3173299733950705600652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (793324933487676400163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3312603137581955600652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (828150784395488900163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-236111318962676400163 : Int) * 793324933487676400163 * (3312603137581955600652 : Int) = (-236111318962676400163 : Int) * 3173299733950705600652 * (828150784395488900163 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P07AtanReduced - ((q11EdgeS003G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P07AtanReduced * ((q11EdgeS003G006082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-236111318962676400163) (3312603137581955600652) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082P07AtanRatio = N3.frac (-236111318962676400163) (3312603137581955600652) := rfl
  have hInt35 : (3312603137581955600652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3312603137581955600652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-236111318962676400163 : Int) * 3312603137581955600652 = (-236111318962676400163 : Int) * 3312603137581955600652 := rfl
  have hBridge38 : ((q11EdgeS003G006082P07AtanReduced - ((q11EdgeS003G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P07AtanReduced * ((q11EdgeS003G006082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082P07AtanDown_exact : rdn q11EdgeS003G006082P07AtanRatio = q11EdgeS003G006082P07AtanDown := by
  have hBridge1 : q11EdgeS003G006082P07AtanRatio = N3.frac (-236111318962676400163) (3312603137581955600652) := rfl
  have hInt2 : 0 < (3312603137581955600652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-78369526885 : Int) * 3312603137581955600652 ≤ (-236111318962676400163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1073758803413155801532 rfl
  have hInt4 : (-236111318962676400163 : Int) * 1099511627776 < ((-78369526885 : Int)+1) * 3312603137581955600652 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2238844334168799799119 rfl
  have hBridge5 : (rdn q11EdgeS003G006082P07AtanRatio) = N3.frac (-78369526885) 1099511627776 := root129_rdn_cert (-78369526885 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-78369526885 : Int) * 1099511627776 = (-78369526885 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082P07AtanRatio) = q11EdgeS003G006082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082P07AtanUp_exact : rup q11EdgeS003G006082P07AtanRatio = q11EdgeS003G006082P07AtanUp := by
  have hBridge1 : q11EdgeS003G006082P07AtanRatio = N3.frac (-236111318962676400163) (3312603137581955600652) := rfl
  have hInt2 : 0 < (3312603137581955600652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-78369526884 : Int)-1) * 3312603137581955600652 < (-236111318962676400163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073758803413155801531 rfl
  have hInt4 : (-236111318962676400163 : Int) * 1099511627776 ≤ (-78369526884 : Int) * 3312603137581955600652 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2238844334168799799120 rfl
  have hBridge5 : (rup q11EdgeS003G006082P07AtanRatio) = N3.frac (-78369526884) 1099511627776 := root129_rup_cert (-78369526884 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P07AtanUp = N3.frac (-19592381721) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-78369526884 : Int) * 274877906944 = (-19592381721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082P07AtanRatio) = q11EdgeS003G006082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082P07AtanH0 : Rat := ((1786477934071863508795352129385359290702786170277091710969686400714623092266856298908765692975093471821430793766505077705593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G006082P07AtanH1 : Rat := ((491914411207023987002493363448290607805901116622036707325109511290311354406981182997305742664543071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G006082P07AtanH2 : Rat := ((1219999268230896928750685117894713427025763742476481891407880055193673870893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G006082P07AtanH3 : Rat := ((144119316650143422925295714877369395464215830238799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G006082P07AtanH4 : Rat := ((13242907971063312281538911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P07AtanP1 : Rat := ((6141782744178737803225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082P07AtanP2 : Rat := ((37721495276691707047127492301101698820400625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082P07AtanP3 : Rat := ((231677228775004888950068916246078085524623731686288981526917015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082P07AtanP4 : Rat := ((1422911205909474764397669679050514038153870732892220605585662815496247128579685500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082P07AtanP5 : Rat := ((8739211490953370957209568346206479342605880567070720416555030155751766947267629335240192985076205191884765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082P07AtanP6 : Rat := ((53674338332865953317432171746219726409560703639718602521571113977469037596600584223533188854505285744398638477326197605156494140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082P07AtanH6_exact : hsum (-q11EdgeS003G006082P07AtanDown ^ 2) 6 0 = q11EdgeS003G006082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge8 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (-6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082P07AtanH5_exact : hsum (-q11EdgeS003G006082P07AtanDown ^ 2) 5 1 = q11EdgeS003G006082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge8 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (-6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6141782744178737803225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH6)) = q11EdgeS003G006082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P07AtanDown ^ 2) 5 0 q11EdgeS003G006082P07AtanH6 q11EdgeS003G006082P07AtanH5 q11EdgeS003G006082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0a0d5ed23fe6e38e : q11EdgeS003G006082P07AtanH4 = N3.frac (13242907971063312281538911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanH4_exact : hsum (-q11EdgeS003G006082P07AtanDown ^ 2) 4 2 = q11EdgeS003G006082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge8 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (-6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P07AtanH4 = N3.frac (13242907971063312281538911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a0d5ed23fe6e38e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6141782744178737803225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6141782744178737803225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH5) = N3.frac (-6141782744178737803225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6141782744178737803225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242907971063312281538911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH5)) = N3.frac (13242907971063312281538911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242907971063312281538911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242907971063312281538911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH5)) = q11EdgeS003G006082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P07AtanDown ^ 2) 4 1 q11EdgeS003G006082P07AtanH5 q11EdgeS003G006082P07AtanH4 q11EdgeS003G006082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba2ed8275acc6571 : q11EdgeS003G006082P07AtanH3 = N3.frac (144119316650143422925295714877369395464215830238799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanH3_exact : hsum (-q11EdgeS003G006082P07AtanDown ^ 2) 3 3 = q11EdgeS003G006082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge8 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (-6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P07AtanH3 = N3.frac (144119316650143422925295714877369395464215830238799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba2ed8275acc6571
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P07AtanH4 = N3.frac (13242907971063312281538911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a0d5ed23fe6e38e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6141782744178737803225 : Int) * (13242907971063312281538911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-81335063659423710981297651648946211674498787975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH4) = N3.frac (-81335063659423710981297651648946211674498787975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-81335063659423710981297651648946211674498787975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144119316650143422925295714877369395464215830238799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH4)) = N3.frac (144119316650143422925295714877369395464215830238799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144119316650143422925295714877369395464215830238799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144119316650143422925295714877369395464215830238799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH4)) = q11EdgeS003G006082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P07AtanDown ^ 2) 3 2 q11EdgeS003G006082P07AtanH4 q11EdgeS003G006082P07AtanH3 q11EdgeS003G006082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a84f7de1ddc8f85 : q11EdgeS003G006082P07AtanH2 = N3.frac (1219999268230896928750685117894713427025763742476481891407880055193673870893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanH2_exact : hsum (-q11EdgeS003G006082P07AtanDown ^ 2) 2 4 = q11EdgeS003G006082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge8 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (-6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P07AtanH2 = N3.frac (1219999268230896928750685117894713427025763742476481891407880055193673870893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a84f7de1ddc8f85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P07AtanH3 = N3.frac (144119316650143422925295714877369395464215830238799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba2ed8275acc6571
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6141782744178737803225 : Int) * (144119316650143422925295714877369395464215830238799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-885149532104682330108010024025820888536519611664409314078608460422326775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH3) = N3.frac (-885149532104682330108010024025820888536519611664409314078608460422326775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-885149532104682330108010024025820888536519611664409314078608460422326775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219999268230896928750685117894713427025763742476481891407880055193673870893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH3)) = N3.frac (1219999268230896928750685117894713427025763742476481891407880055193673870893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219999268230896928750685117894713427025763742476481891407880055193673870893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219999268230896928750685117894713427025763742476481891407880055193673870893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH3)) = q11EdgeS003G006082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P07AtanDown ^ 2) 2 3 q11EdgeS003G006082P07AtanH3 q11EdgeS003G006082P07AtanH2 q11EdgeS003G006082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d34aad7e42313d34 : q11EdgeS003G006082P07AtanH1 = N3.frac (491914411207023987002493363448290607805901116622036707325109511290311354406981182997305742664543071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanH1_exact : hsum (-q11EdgeS003G006082P07AtanDown ^ 2) 1 5 = q11EdgeS003G006082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge8 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (-6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P07AtanH1 = N3.frac (491914411207023987002493363448290607805901116622036707325109511290311354406981182997305742664543071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d34aad7e42313d34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P07AtanH2 = N3.frac (1219999268230896928750685117894713427025763742476481891407880055193673870893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a84f7de1ddc8f85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6141782744178737803225 : Int) * (1219999268230896928750685117894713427025763742476481891407880055193673870893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1498594090706242030756650676875930667323628042350082532657100116621402248346784057998499417805985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH2) = N3.frac (-1498594090706242030756650676875930667323628042350082532657100116621402248346784057998499417805985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1498594090706242030756650676875930667323628042350082532657100116621402248346784057998499417805985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491914411207023987002493363448290607805901116622036707325109511290311354406981182997305742664543071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH2)) = N3.frac (491914411207023987002493363448290607805901116622036707325109511290311354406981182997305742664543071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491914411207023987002493363448290607805901116622036707325109511290311354406981182997305742664543071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491914411207023987002493363448290607805901116622036707325109511290311354406981182997305742664543071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH2)) = q11EdgeS003G006082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P07AtanDown ^ 2) 1 4 q11EdgeS003G006082P07AtanH2 q11EdgeS003G006082P07AtanH1 q11EdgeS003G006082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a4c1fd876c8eb3d : q11EdgeS003G006082P07AtanH0 = N3.frac (1786477934071863508795352129385359290702786170277091710969686400714623092266856298908765692975093471821430793766505077705593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanH0_exact : hsum (-q11EdgeS003G006082P07AtanDown ^ 2) 0 6 = q11EdgeS003G006082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge8 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (-6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P07AtanH0 = N3.frac (1786477934071863508795352129385359290702786170277091710969686400714623092266856298908765692975093471821430793766505077705593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a4c1fd876c8eb3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P07AtanH1 = N3.frac (491914411207023987002493363448290607805901116622036707325109511290311354406981182997305742664543071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d34aad7e42313d34
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6141782744178737803225 : Int) * (491914411207023987002493363448290607805901116622036707325109511290311354406981182997305742664543071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3021231442364143836199856812727938207699944153560183421960533368045709790814648969578536848042045363650104410608935203975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH1) = N3.frac (-3021231442364143836199856812727938207699944153560183421960533368045709790814648969578536848042045363650104410608935203975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3021231442364143836199856812727938207699944153560183421960533368045709790814648969578536848042045363650104410608935203975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786477934071863508795352129385359290702786170277091710969686400714623092266856298908765692975093471821430793766505077705593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH1)) = N3.frac (1786477934071863508795352129385359290702786170277091710969686400714623092266856298908765692975093471821430793766505077705593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786477934071863508795352129385359290702786170277091710969686400714623092266856298908765692975093471821430793766505077705593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786477934071863508795352129385359290702786170277091710969686400714623092266856298908765692975093471821430793766505077705593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P07AtanDown ^ 2)) * q11EdgeS003G006082P07AtanH1)) = q11EdgeS003G006082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P07AtanDown ^ 2) 0 5 q11EdgeS003G006082P07AtanH1 q11EdgeS003G006082P07AtanH0 q11EdgeS003G006082P07AtanH1_exact hBridge33
theorem q11EdgeS003G006082P07AtanP0_exact : (q11EdgeS003G006082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cdd48314fad30e3c : q11EdgeS003G006082P07AtanP1 = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanP1_exact : (q11EdgeS003G006082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G006082P07AtanP1 = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdd48314fad30e3c
  have hBridge2 : q11EdgeS003G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge10 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6141782744178737803225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P07AtanP0 * (q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6141782744178737803225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6141782744178737803225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P07AtanP0 * (q11EdgeS003G006082P07AtanDown ^ 2)) = q11EdgeS003G006082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07AtanDown ^ 2) 0 q11EdgeS003G006082P07AtanP0 q11EdgeS003G006082P07AtanP1 q11EdgeS003G006082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2a8eacc8fbbb1dc8 : q11EdgeS003G006082P07AtanP2 = N3.frac (37721495276691707047127492301101698820400625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanP2_exact : (q11EdgeS003G006082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G006082P07AtanP2 = N3.frac (37721495276691707047127492301101698820400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a8eacc8fbbb1dc8
  have hBridge2 : q11EdgeS003G006082P07AtanP1 = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdd48314fad30e3c
  have hBridge3 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge10 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6141782744178737803225 : Int) * (6141782744178737803225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (37721495276691707047127492301101698820400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P07AtanP1 * (q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (37721495276691707047127492301101698820400625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37721495276691707047127492301101698820400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (37721495276691707047127492301101698820400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P07AtanP1 * (q11EdgeS003G006082P07AtanDown ^ 2)) = q11EdgeS003G006082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07AtanDown ^ 2) 1 q11EdgeS003G006082P07AtanP1 q11EdgeS003G006082P07AtanP2 q11EdgeS003G006082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4a3705e31ef2ec69 : q11EdgeS003G006082P07AtanP3 = N3.frac (231677228775004888950068916246078085524623731686288981526917015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanP3_exact : (q11EdgeS003G006082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G006082P07AtanP3 = N3.frac (231677228775004888950068916246078085524623731686288981526917015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a3705e31ef2ec69
  have hBridge2 : q11EdgeS003G006082P07AtanP2 = N3.frac (37721495276691707047127492301101698820400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a8eacc8fbbb1dc8
  have hBridge3 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge10 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37721495276691707047127492301101698820400625 : Int) * (6141782744178737803225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (231677228775004888950068916246078085524623731686288981526917015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P07AtanP2 * (q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (231677228775004888950068916246078085524623731686288981526917015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231677228775004888950068916246078085524623731686288981526917015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (231677228775004888950068916246078085524623731686288981526917015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P07AtanP2 * (q11EdgeS003G006082P07AtanDown ^ 2)) = q11EdgeS003G006082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07AtanDown ^ 2) 2 q11EdgeS003G006082P07AtanP2 q11EdgeS003G006082P07AtanP3 q11EdgeS003G006082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da64db8e8b9bcbdd : q11EdgeS003G006082P07AtanP4 = N3.frac (1422911205909474764397669679050514038153870732892220605585662815496247128579685500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanP4_exact : (q11EdgeS003G006082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G006082P07AtanP4 = N3.frac (1422911205909474764397669679050514038153870732892220605585662815496247128579685500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da64db8e8b9bcbdd
  have hBridge2 : q11EdgeS003G006082P07AtanP3 = N3.frac (231677228775004888950068916246078085524623731686288981526917015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a3705e31ef2ec69
  have hBridge3 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge10 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231677228775004888950068916246078085524623731686288981526917015625 : Int) * (6141782744178737803225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1422911205909474764397669679050514038153870732892220605585662815496247128579685500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P07AtanP3 * (q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (1422911205909474764397669679050514038153870732892220605585662815496247128579685500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1422911205909474764397669679050514038153870732892220605585662815496247128579685500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1422911205909474764397669679050514038153870732892220605585662815496247128579685500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P07AtanP3 * (q11EdgeS003G006082P07AtanDown ^ 2)) = q11EdgeS003G006082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07AtanDown ^ 2) 3 q11EdgeS003G006082P07AtanP3 q11EdgeS003G006082P07AtanP4 q11EdgeS003G006082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8056727386d42c5c : q11EdgeS003G006082P07AtanP5 = N3.frac (8739211490953370957209568346206479342605880567070720416555030155751766947267629335240192985076205191884765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanP5_exact : (q11EdgeS003G006082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G006082P07AtanP5 = N3.frac (8739211490953370957209568346206479342605880567070720416555030155751766947267629335240192985076205191884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8056727386d42c5c
  have hBridge2 : q11EdgeS003G006082P07AtanP4 = N3.frac (1422911205909474764397669679050514038153870732892220605585662815496247128579685500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da64db8e8b9bcbdd
  have hBridge3 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge10 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1422911205909474764397669679050514038153870732892220605585662815496247128579685500390625 : Int) * (6141782744178737803225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8739211490953370957209568346206479342605880567070720416555030155751766947267629335240192985076205191884765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P07AtanP4 * (q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (8739211490953370957209568346206479342605880567070720416555030155751766947267629335240192985076205191884765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8739211490953370957209568346206479342605880567070720416555030155751766947267629335240192985076205191884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8739211490953370957209568346206479342605880567070720416555030155751766947267629335240192985076205191884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P07AtanP4 * (q11EdgeS003G006082P07AtanDown ^ 2)) = q11EdgeS003G006082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07AtanDown ^ 2) 4 q11EdgeS003G006082P07AtanP4 q11EdgeS003G006082P07AtanP5 q11EdgeS003G006082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c7f5ea478bc300e4 : q11EdgeS003G006082P07AtanP6 = N3.frac (53674338332865953317432171746219726409560703639718602521571113977469037596600584223533188854505285744398638477326197605156494140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanP6_exact : (q11EdgeS003G006082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G006082P07AtanP6 = N3.frac (53674338332865953317432171746219726409560703639718602521571113977469037596600584223533188854505285744398638477326197605156494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c7f5ea478bc300e4
  have hBridge2 : q11EdgeS003G006082P07AtanP5 = N3.frac (8739211490953370957209568346206479342605880567070720416555030155751766947267629335240192985076205191884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8056727386d42c5c
  have hBridge3 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78369526885 : Int) * (-78369526885 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6141782744178737803225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P07AtanDown ^ 2) = (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanDown) := pow_two q11EdgeS003G006082P07AtanDown
  have hBridge10 : (q11EdgeS003G006082P07AtanDown ^ 2) = N3.frac (6141782744178737803225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8739211490953370957209568346206479342605880567070720416555030155751766947267629335240192985076205191884765625 : Int) * (6141782744178737803225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (53674338332865953317432171746219726409560703639718602521571113977469037596600584223533188854505285744398638477326197605156494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P07AtanP5 * (q11EdgeS003G006082P07AtanDown ^ 2)) = N3.frac (53674338332865953317432171746219726409560703639718602521571113977469037596600584223533188854505285744398638477326197605156494140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53674338332865953317432171746219726409560703639718602521571113977469037596600584223533188854505285744398638477326197605156494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (53674338332865953317432171746219726409560703639718602521571113977469037596600584223533188854505285744398638477326197605156494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P07AtanP5 * (q11EdgeS003G006082P07AtanDown ^ 2)) = q11EdgeS003G006082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P07AtanDown ^ 2) 5 q11EdgeS003G006082P07AtanP5 q11EdgeS003G006082P07AtanP6 q11EdgeS003G006082P07AtanP5_exact hBridge19
def q11EdgeS003G006082P07AtanSeries : QI := ⟨((-169256179798011269981620948711950285780406873714573231076458930440121884038908877903561248198369221999004436337409082581875106485991615400268150981401731891805 : Rat) / (693 * 2 ^ 520)), ((-169256179795847449765833012033723688919040621663482920534580588788891675160492642583219897695528611464423300910087514435893962434146923865553764978646875143587 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS003G006082P07AtanShifted : QI := ⟨((197154475479299128539116373022657118076556551719065659119337998053115434537614340010325801896211954760495991391671169347890571508356820262928753480943426091798303616627476223 : Rat) / (330448150634765625 * 2 ^ 520)), ((197154475480330918423943625151590599957626073291585779759828558734567956589962762298055509580221118702214125918066946169303807361379866646468960170987190388511233247672695041 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G006082P07AtanPositive : QI := ⟨((1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279 : Rat) / (330448150634765625 * 2 ^ 520)), ((1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G006082P07AtanValue : QI := ⟨((1535989152249 : Rat) / 1099511627776), ((1535989152251 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3b7fa9ce249380dd : q11EdgeS003G006082P07AtanSeries.lo = N3.frac (-169256179798011269981620948711950285780406873714573231076458930440121884038908877903561248198369221999004436337409082581875106485991615400268150981401731891805) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5617a6941418896b : q11EdgeS003G006082P07AtanSeries.hi = N3.frac (-169256179795847449765833012033723688919040621663482920534580588788891675160492642583219897695528611464423300910087514435893962434146923865553764978646875143587) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanSeries_exact : atser q11EdgeS003G006082P07AtanRatio = q11EdgeS003G006082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082P07AtanRatio q11EdgeS003G006082P07AtanDown q11EdgeS003G006082P07AtanUp q11EdgeS003G006082P07AtanH0 q11EdgeS003G006082P07AtanP6 q11EdgeS003G006082P07AtanSeries
    q11EdgeS003G006082P07AtanDown_exact q11EdgeS003G006082P07AtanUp_exact q11EdgeS003G006082P07AtanH0_exact q11EdgeS003G006082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P07AtanDown = N3.frac (-78369526885) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082P07AtanUp = N3.frac (-19592381721) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G006082P07AtanH0 = N3.frac (1786477934071863508795352129385359290702786170277091710969686400714623092266856298908765692975093471821430793766505077705593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a4c1fd876c8eb3d
  have hBridge7 : q11EdgeS003G006082P07AtanP6 = N3.frac (53674338332865953317432171746219726409560703639718602521571113977469037596600584223533188854505285744398638477326197605156494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c7f5ea478bc300e4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-78369526885 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78369526884 rfl
  have hBridge11 : q11EdgeS003G006082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-78369526885 : Int) * (1786477934071863508795352129385359290702786170277091710969686400714623092266856298908765692975093471821430793766505077705593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-140005430483704164774587782666907913458116531315936726742449487800823537642049230311762109137777243475297610511251010099737484728367805 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanH0) = N3.frac (-140005430483704164774587782666907913458116531315936726742449487800823537642049230311762109137777243475297610511251010099737484728367805) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G006082P07AtanDown) = N3.frac (78369526885) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-78369526885) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (78369526885 : Int) * (53674338332865953317432171746219726409560703639718602521571113977469037596600584223533188854505285744398638477326197605156494140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4206432501012124407611655522829304245971412084932444374148896209296659026181865269912891093622934344520256336306210906132134482186055908203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G006082P07AtanDown) * q11EdgeS003G006082P07AtanP6) = N3.frac (4206432501012124407611655522829304245971412084932444374148896209296659026181865269912891093622934344520256336306210906132134482186055908203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4206432501012124407611655522829304245971412084932444374148896209296659026181865269912891093622934344520256336306210906132134482186055908203125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (323571730847086492893204270986869557382416314225572644165299708407435309706297328454837776432533411116942795100477762010164190937388916015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G006082P07AtanDown) * q11EdgeS003G006082P07AtanP6) / (13 : Rat)) = N3.frac (323571730847086492893204270986869557382416314225572644165299708407435309706297328454837776432533411116942795100477762010164190937388916015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-140005430483704164774587782666907913458116531315936726742449487800823537642049230311762109137777243475297610511251010099737484728367805 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (323571730847086492893204270986869557382416314225572644165299708407435309706297328454837776432533411116942795100477762010164190937388916015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-169256179798011269981620948711950285780406873714573231076458930440121884038908877903561248198369221999004436337409082581875106485991615400268150981401731891805 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanH0) - (((-q11EdgeS003G006082P07AtanDown) * q11EdgeS003G006082P07AtanP6) / (13 : Rat))) = N3.frac (-169256179798011269981620948711950285780406873714573231076458930440121884038908877903561248198369221999004436337409082581875106485991615400268150981401731891805) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-140005430483704164774587782666907913458116531315936726742449487800823537642049230311762109137777243475297610511251010099737484728367805 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (323571730847086492893204270986869557382416314225572644165299708407435309706297328454837776432533411116942795100477762010164190937388916015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-169256179798010821511201994650071135799287285913366699047447413796437070933513025198221995270271983593846300846101274499161097223813469312699511760364134235555 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanH0) + (((-q11EdgeS003G006082P07AtanDown) * q11EdgeS003G006082P07AtanP6) / (13 : Rat))) = N3.frac (-169256179798010821511201994650071135799287285913366699047447413796437070933513025198221995270271983593846300846101274499161097223813469312699511760364134235555) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-19592381721 : Int) * 1099511627776 - (-78369526885 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G006082P07AtanUp - q11EdgeS003G006082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-169256179798010821511201994650071135799287285913366699047447413796437070933513025198221995270271983593846300846101274499161097223813469312699511760364134235555 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-169256179795847449765833012033723688919040621663482920534580588788891675160492642583219897695528611464423300910087514435893962434146923865553764978646875143587 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanH0) + (((-q11EdgeS003G006082P07AtanDown) * q11EdgeS003G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P07AtanUp - q11EdgeS003G006082P07AtanDown)) = N3.frac (-169256179795847449765833012033723688919040621663482920534580588788891675160492642583219897695528611464423300910087514435893962434146923865553764978646875143587) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G006082P07AtanSeries.lo = N3.frac (-169256179798011269981620948711950285780406873714573231076458930440121884038908877903561248198369221999004436337409082581875106485991615400268150981401731891805) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b7fa9ce249380dd
  have hBridge53 : q11EdgeS003G006082P07AtanSeries.hi = N3.frac (-169256179795847449765833012033723688919040621663482920534580588788891675160492642583219897695528611464423300910087514435893962434146923865553764978646875143587) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5617a6941418896b
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-169256179798011269981620948711950285780406873714573231076458930440121884038908877903561248198369221999004436337409082581875106485991615400268150981401731891805 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-169256179798011269981620948711950285780406873714573231076458930440121884038908877903561248198369221999004436337409082581875106485991615400268150981401731891805 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanH0) - (((-q11EdgeS003G006082P07AtanDown) * q11EdgeS003G006082P07AtanP6) / (13 : Rat))) = q11EdgeS003G006082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-169256179795847449765833012033723688919040621663482920534580588788891675160492642583219897695528611464423300910087514435893962434146923865553764978646875143587 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-169256179795847449765833012033723688919040621663482920534580588788891675160492642583219897695528611464423300910087514435893962434146923865553764978646875143587 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G006082P07AtanDown * q11EdgeS003G006082P07AtanH0) + (((-q11EdgeS003G006082P07AtanDown) * q11EdgeS003G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P07AtanUp - q11EdgeS003G006082P07AtanDown)) = q11EdgeS003G006082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_37dc0ffdf3ac971a : q11EdgeS003G006082P07AtanShifted.lo = N3.frac (197154475479299128539116373022657118076556551719065659119337998053115434537614340010325801896211954760495991391671169347890571508356820262928753480943426091798303616627476223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e27fd87b7d669810 : q11EdgeS003G006082P07AtanShifted.hi = N3.frac (197154475480330918423943625151590599957626073291585779759828558734567956589962762298055509580221118702214125918066946169303807361379866646468960170987190388511233247672695041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanShifted_exact : atanS q11EdgeS003G006082P07AtanReduced = q11EdgeS003G006082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082P07AtanReduced q11EdgeS003G006082P07AtanRatio q11EdgeS003G006082P07AtanIndex q11EdgeS003G006082P07AtanSeries q11EdgeS003G006082P07AtanShifted
    q11EdgeS003G006082P07AtanIndex_exact q11EdgeS003G006082P07AtanRatio_exact q11EdgeS003G006082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G006082P07AtanSeries.lo = N3.frac (-169256179798011269981620948711950285780406873714573231076458930440121884038908877903561248198369221999004436337409082581875106485991615400268150981401731891805) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b7fa9ce249380dd
  have hBridge9 : q11EdgeS003G006082P07AtanSeries.hi = N3.frac (-169256179795847449765833012033723688919040621663482920534580588788891675160492642583219897695528611464423300910087514435893962434146923865553764978646875143587) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5617a6941418896b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-169256179798011269981620948711950285780406873714573231076458930440121884038908877903561248198369221999004436337409082581875106485991615400268150981401731891805 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (197154475479299128539116373022657118076556551719065659119337998053115434537614340010325801896211954760495991391671169347890571508356820262928753480943426091798303616627476223 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G006082P07AtanSeries.lo) = N3.frac (197154475479299128539116373022657118076556551719065659119337998053115434537614340010325801896211954760495991391671169347890571508356820262928753480943426091798303616627476223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-169256179795847449765833012033723688919040621663482920534580588788891675160492642583219897695528611464423300910087514435893962434146923865553764978646875143587 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (197154475480330918423943625151590599957626073291585779759828558734567956589962762298055509580221118702214125918066946169303807361379866646468960170987190388511233247672695041 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G006082P07AtanSeries.hi) = N3.frac (197154475480330918423943625151590599957626073291585779759828558734567956589962762298055509580221118702214125918066946169303807361379866646468960170987190388511233247672695041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G006082P07AtanShifted.lo = N3.frac (197154475479299128539116373022657118076556551719065659119337998053115434537614340010325801896211954760495991391671169347890571508356820262928753480943426091798303616627476223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37dc0ffdf3ac971a
  have hBridge21 : q11EdgeS003G006082P07AtanShifted.hi = N3.frac (197154475480330918423943625151590599957626073291585779759828558734567956589962762298055509580221118702214125918066946169303807361379866646468960170987190388511233247672695041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e27fd87b7d669810
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (197154475479299128539116373022657118076556551719065659119337998053115434537614340010325801896211954760495991391671169347890571508356820262928753480943426091798303616627476223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (197154475479299128539116373022657118076556551719065659119337998053115434537614340010325801896211954760495991391671169347890571508356820262928753480943426091798303616627476223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G006082P07AtanSeries.lo) = q11EdgeS003G006082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (197154475480330918423943625151590599957626073291585779759828558734567956589962762298055509580221118702214125918066946169303807361379866646468960170987190388511233247672695041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (197154475480330918423943625151590599957626073291585779759828558734567956589962762298055509580221118702214125918066946169303807361379866646468960170987190388511233247672695041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G006082P07AtanSeries.hi) = q11EdgeS003G006082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G006082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_92308c09f916c254 : q11EdgeS003G006082P07AtanPositive.lo = N3.frac (1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d0766fd1dba3183 : q11EdgeS003G006082P07AtanPositive.hi = N3.frac (1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P07AtanPositive_exact : atanP q11EdgeS003G006082P07AtanMagnitude = q11EdgeS003G006082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082P07AtanMagnitude q11EdgeS003G006082P07AtanReduced q11EdgeS003G006082P07AtanShifted q11EdgeS003G006082P07AtanPositive
    q11EdgeS003G006082P07AtanReduced_exact q11EdgeS003G006082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P07AtanMagnitude = N3.frac (793324933487676400163) (139303403631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (139303403631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139303403631249999999 rfl
  have hInt7 : (1 : Int) * 139303403631250000000 < (793324933487676400163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654021529856426400162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082P07AtanShifted.lo = N3.frac (197154475479299128539116373022657118076556551719065659119337998053115434537614340010325801896211954760495991391671169347890571508356820262928753480943426091798303616627476223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37dc0ffdf3ac971a
  have hBridge24 : q11EdgeS003G006082P07AtanShifted.hi = N3.frac (197154475480330918423943625151590599957626073291585779759828558734567956589962762298055509580221118702214125918066946169303807361379866646468960170987190388511233247672695041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e27fd87b7d669810
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (197154475480330918423943625151590599957626073291585779759828558734567956589962762298055509580221118702214125918066946169303807361379866646468960170987190388511233247672695041 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P07AtanShifted.hi) = N3.frac (1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (197154475479299128539116373022657118076556551719065659119337998053115434537614340010325801896211954760495991391671169347890571508356820262928753480943426091798303616627476223 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P07AtanShifted.lo) = N3.frac (1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082P07AtanPositive.lo = N3.frac (1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92308c09f916c254
  have hBridge46 : q11EdgeS003G006082P07AtanPositive.hi = N3.frac (1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d0766fd1dba3183
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P07AtanShifted.hi) = q11EdgeS003G006082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P07AtanShifted.lo) = q11EdgeS003G006082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082P07AtanValue_exact : atanI q11EdgeS003G006082P07AtanArgument = q11EdgeS003G006082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082P07AtanArgument q11EdgeS003G006082P07AtanMagnitude q11EdgeS003G006082P07AtanPositive q11EdgeS003G006082P07AtanValue
    q11EdgeS003G006082P07AtanMagnitude_exact q11EdgeS003G006082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P07AtanArgument = N3.frac (793324933487676400163) (139303403631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (139303403631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139303403631249999999 rfl
  have hInt7 : (0 : Int) * 139303403631250000000 ≤ (793324933487676400163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793324933487676400163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P07AtanPositive.lo = N3.frac (1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92308c09f916c254
  have hBridge10 : q11EdgeS003G006082P07AtanPositive.hi = N3.frac (1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d0766fd1dba3183
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1535989152249 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 720994770052104422732205162699557625484734063523637911136162669097283921935357832302918931935278300046128574561800482118571297621641996586617667687617805051765938243453845504 rfl
  have hInt13 : (1584489599785861153112438576991901589036945681626254724693077774086402593731937364825683409473616369873684091466383291862252286135522602231000560750444728391756837500953921279 : Int) * 1099511627776 < ((1535989152249 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 413235075583908735227365067251205480758332405430284038419797789948026438518861900964134155055647490406653661488399082486122481771507292106360667122100978948234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G006082P07AtanPositive.lo) = N3.frac (1535989152249) 1099511627776 := root129_rdn_cert (1535989152249 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1535989152251 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 721229906440809336858319209206352994917583526900788237573424997367770858208273713004118924465893387828906477845469505160711098477902035960058806804169927908716702187957256191 rfl
  have hInt17 : (1584489599786892943002936978349015136707813054348528660864783667112624725532065589408639668959896632481737491427733697635929433168796646437564236337454239131934658806047734017 : Int) * 1099511627776 ≤ (1535989152251 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 412999939195203821101251020744410111325482942053133711982535461677539502245946020262934162525032402623875758204730059443982680915247252732919528005548856091283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G006082P07AtanPositive.hi) = N3.frac (1535989152251) 1099511627776 := root129_rup_cert (1535989152251 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082P07AtanValue.lo = N3.frac (1535989152249) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082P07AtanValue.hi = N3.frac (1535989152251) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1535989152249 : Int) * 1099511627776 = (1535989152249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082P07AtanPositive.lo) = q11EdgeS003G006082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1535989152251 : Int) * 1099511627776 = (1535989152251 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082P07AtanPositive.hi) = q11EdgeS003G006082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082P07 : EV := ⟨⟨((-176433145421 : Rat) / 274877906944), ((-705732581681 : Rat) / 1099511627776)⟩, ⟨((268540889475 : Rat) / 1099511627776), ((537081778953 : Rat) / 2199023255552)⟩, ⟨((1535989152249 : Rat) / 1099511627776), ((1535989152251 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G006082P07AtU_exact : edge q11EdgeS003G006082P07U q11EdgeS003G006082Y = q11EdgeS003G006082P07 := by
  refine q11Edge082_exact q11EdgeS003G006082P07U q11EdgeS003G006082Y q11EdgeS003G006082P07LogArgument q11EdgeS003G006082P07AtanArgument q11EdgeS003G006082P07LogValue q11EdgeS003G006082P07AtanValue q11EdgeS003G006082P07
    q11EdgeS003G006082P07LogArgument_exact q11EdgeS003G006082P07AtanArgument_exact q11EdgeS003G006082P07LogValue_exact q11EdgeS003G006082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P07U = N3.frac (793324933487676400163) (630920692057970200625) := rfl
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
  have hInt17 : 0 < (630920692057970200625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630920692057970200624 rfl
  have hInt18 : (0 : Int) * 630920692057970200625 ≤ (793324933487676400163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793324933487676400163 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082P07LogValue.lo = N3.frac (268540889475) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G006082P07LogValue.hi = N3.frac (537081778953) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (268540889475 : Int) * (1099511627776 : Int) = (268540889475 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.lo) = N3.frac (268540889475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (537081778953 : Int) * (2199023255552 : Int) = (537081778953 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.hi) = N3.frac (537081778953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082P07AtanValue.lo = N3.frac (1535989152249) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082P07AtanValue.hi = N3.frac (1535989152251) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((268540889475 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830970738301 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.lo) - (1 : Rat)) = N3.frac (-830970738301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630920692057970200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (693704637122219250643695042560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (793324933487676400163 : Int) * (-830970738301 : Int) * (693704637122219250643695042560000 : Int) = (-659229805692846177128422026743063 : Int) * 630920692057970200625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.lo) - (1 : Rat))) = N3.frac (-659229805692846177128422026743063) (693704637122219250643695042560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1535989152249 : Int) * (8671307964027740633046188032 : Int) = (2674606460612049446302265625 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082P07AtanValue.lo) = N3.frac (2674606460612049446302265625) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (693704637122219250643695042560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (693704637122219250643695042560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-659229805692846177128422026743063 : Int) * 8671307964027740633046188032 + (2674606460612049446302265625 : Int) * 693704637122219250643695042560000) * (693704637122219250643695042560000 : Int) = (-445261288843882221424240776743063 : Int) * 693704637122219250643695042560000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P07AtanValue.lo)) = N3.frac (-445261288843882221424240776743063) (693704637122219250643695042560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((537081778953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661941476599 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1661941476599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630920692057970200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (793324933487676400163 : Int) * (-1661941476599 : Int) * (1387409274244438501287390085120000 : Int) = (-1318459611383312379456381024285637 : Int) * 630920692057970200625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1318459611383312379456381024285637) (1387409274244438501287390085120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (1535989152251 : Int) * (8671307964027740633046188032 : Int) = (2674606460615532031393046875 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082P07AtanValue.hi) = N3.frac (2674606460615532031393046875) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1318459611383312379456381024285637 : Int) * 8671307964027740633046188032 + (2674606460615532031393046875 : Int) * 1387409274244438501287390085120000) * (1387409274244438501287390085120000 : Int) = (-890522577684827254433493524285637 : Int) * 1387409274244438501287390085120000 * 8671307964027740633046188032 := rfl
  have hBridge77 : ((q11EdgeS003G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P07AtanValue.hi)) = N3.frac (-890522577684827254433493524285637) (1387409274244438501287390085120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (693704637122219250643695042560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-705732581684 : Int) * 693704637122219250643695042560000 ≤ (-445261288843882221424240776743063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49525578864943701341253624922112 rfl
  have hInt80 : (-445261288843882221424240776743063 : Int) * 1099511627776 < ((-705732581684 : Int)+1) * 693704637122219250643695042560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644179058257275549302441417637887 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P07AtanValue.lo))) = N3.frac (-705732581684) 1099511627776 := root129_rdn_cert (-705732581684 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1387409274244438501287390085120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-705732581681 : Int)-1) * 1387409274244438501287390085120000 < (-890522577684827254433493524285637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553705424489307781891607324786687 rfl
  have hInt84 : (-890522577684827254433493524285637 : Int) * 1099511627776 ≤ (-705732581681 : Int) * 1387409274244438501287390085120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 833703849755130719395782760333312 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P07AtanValue.hi))) = N3.frac (-705732581681) 1099511627776 := root129_rup_cert (-705732581681 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082P07.g.lo = N3.frac (-176433145421) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-705732581684 : Int) * 274877906944 = (-176433145421 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P07AtanValue.lo))) = q11EdgeS003G006082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082P07.g.hi = N3.frac (-705732581681) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-705732581681 : Int) * 1099511627776 = (-705732581681 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P07AtanValue.hi))) = q11EdgeS003G006082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082P07.l.lo = N3.frac (268540889475) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (268540889475 : Int) * 1099511627776 = (268540889475 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.lo) = q11EdgeS003G006082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082P07.l.hi = N3.frac (537081778953) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (537081778953 : Int) * 2199023255552 = (537081778953 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P07LogValue.hi) = q11EdgeS003G006082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082P07.a.lo = N3.frac (1535989152249) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1535989152249 : Int) * 1099511627776 = (1535989152249 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082P07AtanValue.lo = q11EdgeS003G006082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082P07.a.hi = N3.frac (1535989152251) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1535989152251 : Int) * 1099511627776 = (1535989152251 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G006082P07AtanValue.hi = q11EdgeS003G006082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082P07_exact : edge (q11EdgeS003G006082X - pinnedEdge 7) q11EdgeS003G006082Y = q11EdgeS003G006082P07 := by
  rw [q11EdgeS003G006082P07U_exact]
  exact q11EdgeS003G006082P07AtU_exact

end Li2Lean.P0.Q11Data
end
