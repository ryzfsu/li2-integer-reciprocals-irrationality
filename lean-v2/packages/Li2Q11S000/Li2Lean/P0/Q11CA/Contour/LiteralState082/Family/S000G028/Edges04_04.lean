/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G028.Coordinates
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
def q11EdgeS000G028082P04U : Rat := ((8279848620820271116819 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082P04LogArgument : Rat := ((68618557300320186875714656584647489544678761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082P04AtanArgument : Rat := ((8279848620820271116819 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082P04U_exact : q11EdgeS000G028082X - pinnedEdge 4 = q11EdgeS000G028082P04U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 32 - (24 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (8279848620820271116819 : Int) * 5002389890224093405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G028082X - pinnedEdge 4) = N3.frac (8279848620820271116819) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082P04U = N3.frac (8279848620820271116819) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8279848620820271116819 : Int) * 5002389890224093405000 = (8279848620820271116819 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X - pinnedEdge 4) = q11EdgeS000G028082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082P04LogArgument_exact : q11EdgeS000G028082P04U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082P04LogArgument := by
  have hBridge1 : q11EdgeS000G028082P04U = N3.frac (8279848620820271116819) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8279848620820271116819 : Int) * (8279848620820271116819 : Int) * (25023904613816217267225568754164494025000000 : Int) = (68555893183699345749912156584647489544678761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082P04U * q11EdgeS000G028082P04U) = N3.frac (68555893183699345749912156584647489544678761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04U ^ 2) = (q11EdgeS000G028082P04U * q11EdgeS000G028082P04U) := pow_two q11EdgeS000G028082P04U
  have hBridge8 : (q11EdgeS000G028082P04U ^ 2) = N3.frac (68555893183699345749912156584647489544678761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt10 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50065603610000000 : Int) * (50065603610000000 : Int) * (1000956184552648690689022750166579761 : Int) = (2506564664833645032100000000000000 : Int) * 1000477978044818681 * 1000477978044818681 := rfl
  have hBridge14 : (q11EdgeS000G028082Y * q11EdgeS000G028082Y) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G028082Y ^ 2) = (q11EdgeS000G028082Y * q11EdgeS000G028082Y) := pow_two q11EdgeS000G028082Y
  have hBridge16 : (q11EdgeS000G028082Y ^ 2) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := hBridge15.trans hBridge14
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68555893183699345749912156584647489544678761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (68618557300320186875714656584647489544678761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082P04U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (68618557300320186875714656584647489544678761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082P04LogArgument = N3.frac (68618557300320186875714656584647489544678761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68618557300320186875714656584647489544678761 : Int) * 25023904613816217267225568754164494025000000 = (68618557300320186875714656584647489544678761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082P04U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082P04AtanArgument_exact : q11EdgeS000G028082P04U / q11EdgeS000G028082Y = q11EdgeS000G028082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G028082P04U = N3.frac (8279848620820271116819) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8279848620820271116819 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (8279848620820271116819 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082P04U / q11EdgeS000G028082Y) = N3.frac (8279848620820271116819) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082P04AtanArgument = N3.frac (8279848620820271116819) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8279848620820271116819 : Int) * 250328018050000000000 = (8279848620820271116819 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082P04U / q11EdgeS000G028082Y) = q11EdgeS000G028082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082P04LogK : Int := 2
def q11EdgeS000G028082P04LogDown : Rat := ((753748293853 : Rat) / 1099511627776)
def q11EdgeS000G028082P04LogUp : Rat := ((376874146927 : Rat) / 549755813888)
def q11EdgeS000G028082P04LogY : Rat := ((-345763333923 : Rat) / 1853259921629)
theorem q11EdgeS000G028082P04LogK_exact : logRed q11EdgeS000G028082P04LogArgument = q11EdgeS000G028082P04LogK := by
  have hBridge1 : q11EdgeS000G028082P04LogArgument = N3.frac (68618557300320186875714656584647489544678761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3523701013299911798801169573263508659757159 : Int) * 68618557300320186875714656584647489544678761 + (9662412146376961376745408087259574989090117 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082P04LogArgument.num = (68618557300320186875714656584647489544678761 : Int) ∧ q11EdgeS000G028082P04LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (-3523701013299911798801169573263508659757159) (9662412146376961376745408087259574989090117) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68618557300320186875714656584647489544678761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68618557300320186875714656584647489544678761 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68618557300320186875714656584647489544678761 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50047809227632434534451137508328988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68618557300320186875714656584647489544678761 : Int) * 1 * (50047809227632434534451137508328988050000000 : Int) = (68618557300320186875714656584647489544678761 : Int) * 25023904613816217267225568754164494025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082P04LogArgument / pow2z (1 : Int)) = N3.frac (68618557300320186875714656584647489544678761) (50047809227632434534451137508328988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50047809227632434534451137508328988050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50047809227632434534451137508328988049999999 rfl
  have hInt41 : (4 : Int) * 50047809227632434534451137508328988050000000 < (68618557300320186875714656584647489544678761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5664434990430822489339419720626516434036282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G028082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G028082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68618557300320186875714656584647489544678761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G028082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G028082P04LogDown_exact : rdn (q11EdgeS000G028082P04LogArgument / pow2z q11EdgeS000G028082P04LogK) = q11EdgeS000G028082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P04LogArgument = N3.frac (68618557300320186875714656584647489544678761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100095618455264869068902275016657976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68618557300320186875714656584647489544678761 : Int) * 1 * (100095618455264869068902275016657976100000000 : Int) = (68618557300320186875714656584647489544678761 : Int) * 25023904613816217267225568754164494025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P04LogArgument / pow2z q11EdgeS000G028082P04LogK) = N3.frac (68618557300320186875714656584647489544678761) (100095618455264869068902275016657976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100095618455264869068902275016657976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753748293853 : Int) * 100095618455264869068902275016657976100000000 ≤ (68618557300320186875714656584647489544678761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99022291815011371290461321002634672824865536 rfl
  have hInt18 : (68618557300320186875714656584647489544678761 : Int) * 1099511627776 < ((753748293853 : Int)+1) * 100095618455264869068902275016657976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073326640253497778440954014023303275134463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082P04LogArgument / pow2z q11EdgeS000G028082P04LogK)) = N3.frac (753748293853) 1099511627776 := root129_rdn_cert (753748293853 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P04LogDown = N3.frac (753748293853) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753748293853 : Int) * 1099511627776 = (753748293853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082P04LogArgument / pow2z q11EdgeS000G028082P04LogK)) = q11EdgeS000G028082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P04LogUp_exact : rup (q11EdgeS000G028082P04LogArgument / pow2z q11EdgeS000G028082P04LogK) = q11EdgeS000G028082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P04LogArgument = N3.frac (68618557300320186875714656584647489544678761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100095618455264869068902275016657976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68618557300320186875714656584647489544678761 : Int) * 1 * (100095618455264869068902275016657976100000000 : Int) = (68618557300320186875714656584647489544678761 : Int) * 25023904613816217267225568754164494025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P04LogArgument / pow2z q11EdgeS000G028082P04LogK) = N3.frac (68618557300320186875714656584647489544678761) (100095618455264869068902275016657976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100095618455264869068902275016657976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753748293854 : Int)-1) * 100095618455264869068902275016657976100000000 < (68618557300320186875714656584647489544678761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99022291815011371290461321002634672824865535 rfl
  have hInt18 : (68618557300320186875714656584647489544678761 : Int) * 1099511627776 ≤ (753748293854 : Int) * 100095618455264869068902275016657976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1073326640253497778440954014023303275134464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082P04LogArgument / pow2z q11EdgeS000G028082P04LogK)) = N3.frac (753748293854) 1099511627776 := root129_rup_cert (753748293854 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P04LogUp = N3.frac (376874146927) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753748293854 : Int) * 549755813888 = (376874146927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082P04LogArgument / pow2z q11EdgeS000G028082P04LogK)) = q11EdgeS000G028082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P04LogY_exact : logCoordinate q11EdgeS000G028082P04LogDown = q11EdgeS000G028082P04LogY := by
  have hBridge1 : q11EdgeS000G028082P04LogDown = N3.frac (753748293853) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753748293853 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345763333923 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082P04LogDown - (1 : Rat)) = N3.frac (-345763333923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753748293853 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853259921629 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082P04LogDown + (1 : Rat)) = N3.frac (1853259921629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345763333923 : Int) * 1099511627776 * (1853259921629 : Int) = (-345763333923 : Int) * 1099511627776 * (1853259921629 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082P04LogDown - (1 : Rat)) / (q11EdgeS000G028082P04LogDown + (1 : Rat))) = N3.frac (-345763333923) (1853259921629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082P04LogDown = ((q11EdgeS000G028082P04LogDown - (1 : Rat)) / (q11EdgeS000G028082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082P04LogDown = N3.frac (-345763333923) (1853259921629) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt23 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345763333923 : Int) * 1853259921629 = (-345763333923 : Int) * 1853259921629 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082P04LogDown = q11EdgeS000G028082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082P04LogH0 : Rat := ((26597617932154055556432123275173495089659229920047161371306110793353369964491740490578010950053563597477802012116587950907316 : Rat) / 26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055)
def q11EdgeS000G028082P04LogH1 : Rat := ((7817307897272673529899812211274983706842060020631411666848674803112387374730467200657977770374878327 : Rat) / 22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565)
def q11EdgeS000G028082P04LogH2 : Rat := ((457056468171468419566503378859460763905909449743996816090726175110481252256 : Rat) / 2228336081834199238465869007353598566795537012653833519186623850111140354655)
def q11EdgeS000G028082P04LogH3 : Rat := ((133372212683468990962379914869321343979053177291495 : Rat) / 908314109694122676664330723287117259091850835919837)
def q11EdgeS000G028082P04LogH4 : Rat := ((38856266256049531465279412 : Rat) / 340022661374516394979350459)
def q11EdgeS000G028082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P04LogP1 : Rat := ((119552283085548002569929 : Rat) / 3434572337116327222013641)
def q11EdgeS000G028082P04LogP2 : Rat := ((14292748390967007033968218939518578788535065041 : Rat) / 11796287138884710086549749653079444923270790076881)
def q11EdgeS000G028082P04LogP3 : Rat := ((1708730701707398344669753221054647628721587560424678014568599165752089 : Rat) / 40515201487894531608470345588247246669009763866433336712484070002020733721)
def q11EdgeS000G028082P04LogP4 : Rat := ((204282656567489968556670975721687360847779385206794604633634442742504518703212195214100331681 : Rat) / 139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161)
def q11EdgeS000G028082P04LogP5 : Rat := ((24422457987424342549575785167284312635512635293074830517877068699609807148032523740111660566124046532023839296620649 : Rat) / 477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201)
def q11EdgeS000G028082P04LogP6 : Rat := ((2919760610957457940247986487860938979240868801150111289372592783626047244828524239401466110656350265113882258096292957036463580377007863921 : Rat) / 1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841)
theorem q11EdgeS000G028082P04LogH6_exact : hsum (q11EdgeS000G028082P04LogY ^ 2) 6 0 = q11EdgeS000G028082P04LogH6 := by
  have hBridge1 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt2 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge6 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge8 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082P04LogH5_exact : hsum (q11EdgeS000G028082P04LogY ^ 2) 5 1 = q11EdgeS000G028082P04LogH5 := by
  have hBridge1 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt2 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge6 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge8 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119552283085548002569929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3434572337116327222013641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH6)) = q11EdgeS000G028082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 5 0 q11EdgeS000G028082P04LogH6 q11EdgeS000G028082P04LogH5 q11EdgeS000G028082P04LogH6_exact hBridge32
theorem q11EdgeS000G028082P04LogH4_exact : hsum (q11EdgeS000G028082P04LogY ^ 2) 4 2 = q11EdgeS000G028082P04LogH4 := by
  have hBridge1 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt2 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge6 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge8 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P04LogH4 = N3.frac (38856266256049531465279412) (340022661374516394979350459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37780295708279599442150051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119552283085548002569929 : Int) * (1 : Int) * (37780295708279599442150051 : Int) = (119552283085548002569929 : Int) * 3434572337116327222013641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH5) = N3.frac (119552283085548002569929) (37780295708279599442150051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37780295708279599442150051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340022661374516394979350459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37780295708279599442150051 + (119552283085548002569929 : Int) * 9) * (340022661374516394979350459 : Int) = (38856266256049531465279412 : Int) * 9 * 37780295708279599442150051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH5)) = N3.frac (38856266256049531465279412) (340022661374516394979350459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340022661374516394979350459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340022661374516394979350459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38856266256049531465279412 : Int) * 340022661374516394979350459 = (38856266256049531465279412 : Int) * 340022661374516394979350459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH5)) = q11EdgeS000G028082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 4 1 q11EdgeS000G028082P04LogH5 q11EdgeS000G028082P04LogH4 q11EdgeS000G028082P04LogH5_exact hBridge32
theorem q11EdgeS000G028082P04LogH3_exact : hsum (q11EdgeS000G028082P04LogY ^ 2) 3 3 = q11EdgeS000G028082P04LogH3 := by
  have hBridge1 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt2 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge6 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge8 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P04LogH3 = N3.frac (133372212683468990962379914869321343979053177291495) (908314109694122676664330723287117259091850835919837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P04LogH4 = N3.frac (38856266256049531465279412) (340022661374516394979350459) := rfl
  have hInt19 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340022661374516394979350459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129759158527731810952047246183873894155978690845691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119552283085548002569929 : Int) * (38856266256049531465279412 : Int) * (129759158527731810952047246183873894155978690845691 : Int) = (516150593676740001476095526492492831867783777972 : Int) * 3434572337116327222013641 * 340022661374516394979350459 := rfl
  have hBridge23 : ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH4) = N3.frac (516150593676740001476095526492492831867783777972) (129759158527731810952047246183873894155978690845691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129759158527731810952047246183873894155978690845691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (908314109694122676664330723287117259091850835919837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129759158527731810952047246183873894155978690845691 + (516150593676740001476095526492492831867783777972 : Int) * 7) * (908314109694122676664330723287117259091850835919837 : Int) = (133372212683468990962379914869321343979053177291495 : Int) * 7 * 129759158527731810952047246183873894155978690845691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH4)) = N3.frac (133372212683468990962379914869321343979053177291495) (908314109694122676664330723287117259091850835919837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (908314109694122676664330723287117259091850835919837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908314109694122676664330723287117259091850835919837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133372212683468990962379914869321343979053177291495 : Int) * 908314109694122676664330723287117259091850835919837 = (133372212683468990962379914869321343979053177291495 : Int) * 908314109694122676664330723287117259091850835919837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH4)) = q11EdgeS000G028082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 3 2 q11EdgeS000G028082P04LogH4 q11EdgeS000G028082P04LogH3 q11EdgeS000G028082P04LogH4_exact hBridge32
theorem q11EdgeS000G028082P04LogH2_exact : hsum (q11EdgeS000G028082P04LogY ^ 2) 2 4 = q11EdgeS000G028082P04LogH2 := by
  have hBridge1 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt2 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge6 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge8 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P04LogH2 = N3.frac (457056468171468419566503378859460763905909449743996816090726175110481252256) (2228336081834199238465869007353598566795537012653833519186623850111140354655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P04LogH3 = N3.frac (133372212683468990962379914869321343979053177291495) (908314109694122676664330723287117259091850835919837) := rfl
  have hInt19 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (908314109694122676664330723287117259091850835919837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (445667216366839847693173801470719713359107402530766703837324770022228070931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119552283085548002569929 : Int) * (133372212683468990962379914869321343979053177291495 : Int) * (445667216366839847693173801470719713359107402530766703837324770022228070931 : Int) = (2277850360925714374665915477748210109360409442646022450680281017650636265 : Int) * 3434572337116327222013641 * 908314109694122676664330723287117259091850835919837 := rfl
  have hBridge23 : ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH3) = N3.frac (2277850360925714374665915477748210109360409442646022450680281017650636265) (445667216366839847693173801470719713359107402530766703837324770022228070931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (445667216366839847693173801470719713359107402530766703837324770022228070931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2228336081834199238465869007353598566795537012653833519186623850111140354655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 445667216366839847693173801470719713359107402530766703837324770022228070931 + (2277850360925714374665915477748210109360409442646022450680281017650636265 : Int) * 5) * (2228336081834199238465869007353598566795537012653833519186623850111140354655 : Int) = (457056468171468419566503378859460763905909449743996816090726175110481252256 : Int) * 5 * 445667216366839847693173801470719713359107402530766703837324770022228070931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH3)) = N3.frac (457056468171468419566503378859460763905909449743996816090726175110481252256) (2228336081834199238465869007353598566795537012653833519186623850111140354655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2228336081834199238465869007353598566795537012653833519186623850111140354655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2228336081834199238465869007353598566795537012653833519186623850111140354655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (457056468171468419566503378859460763905909449743996816090726175110481252256 : Int) * 2228336081834199238465869007353598566795537012653833519186623850111140354655 = (457056468171468419566503378859460763905909449743996816090726175110481252256 : Int) * 2228336081834199238465869007353598566795537012653833519186623850111140354655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH3)) = q11EdgeS000G028082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 2 3 q11EdgeS000G028082P04LogH3 q11EdgeS000G028082P04LogH2 q11EdgeS000G028082P04LogH3_exact hBridge32
theorem q11EdgeS000G028082P04LogH1_exact : hsum (q11EdgeS000G028082P04LogY ^ 2) 1 5 = q11EdgeS000G028082P04LogH1 := by
  have hBridge1 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt2 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge6 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge8 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P04LogH1 = N3.frac (7817307897272673529899812211274983706842060020631411666848674803112387374730467200657977770374878327) (22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P04LogH2 = N3.frac (457056468171468419566503378859460763905909449743996816090726175110481252256) (2228336081834199238465869007353598566795537012653833519186623850111140354655) := rfl
  have hInt19 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2228336081834199238465869007353598566795537012653833519186623850111140354655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7653381464465925071093873805819869610172052770828292262731594237343231632700030263383476983987848855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119552283085548002569929 : Int) * (457056468171468419566503378859460763905909449743996816090726175110481252256 : Int) * (7653381464465925071093873805819869610172052770828292262731594237343231632700030263383476983987848855 : Int) = (54642144268916152935312801818371365556669083267706468039026855256385247343478979091500262129009824 : Int) * 3434572337116327222013641 * 2228336081834199238465869007353598566795537012653833519186623850111140354655 := rfl
  have hBridge23 : ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH2) = N3.frac (54642144268916152935312801818371365556669083267706468039026855256385247343478979091500262129009824) (7653381464465925071093873805819869610172052770828292262731594237343231632700030263383476983987848855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7653381464465925071093873805819869610172052770828292262731594237343231632700030263383476983987848855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7653381464465925071093873805819869610172052770828292262731594237343231632700030263383476983987848855 + (54642144268916152935312801818371365556669083267706468039026855256385247343478979091500262129009824 : Int) * 3) * (22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565 : Int) = (7817307897272673529899812211274983706842060020631411666848674803112387374730467200657977770374878327 : Int) * 3 * 7653381464465925071093873805819869610172052770828292262731594237343231632700030263383476983987848855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH2)) = N3.frac (7817307897272673529899812211274983706842060020631411666848674803112387374730467200657977770374878327) (22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7817307897272673529899812211274983706842060020631411666848674803112387374730467200657977770374878327 : Int) * 22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565 = (7817307897272673529899812211274983706842060020631411666848674803112387374730467200657977770374878327 : Int) * 22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH2)) = q11EdgeS000G028082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 1 4 q11EdgeS000G028082P04LogH2 q11EdgeS000G028082P04LogH1 q11EdgeS000G028082P04LogH2_exact hBridge32
theorem q11EdgeS000G028082P04LogH0_exact : hsum (q11EdgeS000G028082P04LogY ^ 2) 0 6 = q11EdgeS000G028082P04LogH0 := by
  have hBridge1 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt2 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge6 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge8 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P04LogH0 = N3.frac (26597617932154055556432123275173495089659229920047161371306110793353369964491740490578010950053563597477802012116587950907316) (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P04LogH1 = N3.frac (7817307897272673529899812211274983706842060020631411666848674803112387374730467200657977770374878327) (22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565) := rfl
  have hInt19 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119552283085548002569929 : Int) * (7817307897272673529899812211274983706842060020631411666848674803112387374730467200657977770374878327 : Int) * (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 : Int) = (311525668900544223366333417798378796670939266117381506556826320091165000619603455572178975415716664886618928519978894676261 : Int) * 3434572337116327222013641 * 22960144393397775213281621417459608830516158312484876788194782712029694898100090790150430951963546565 := rfl
  have hBridge23 : ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH1) = N3.frac (311525668900544223366333417798378796670939266117381506556826320091165000619603455572178975415716664886618928519978894676261) (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 + (311525668900544223366333417798378796670939266117381506556826320091165000619603455572178975415716664886618928519978894676261 : Int) * 1) * (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 : Int) = (26597617932154055556432123275173495089659229920047161371306110793353369964491740490578010950053563597477802012116587950907316 : Int) * 1 * 26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH1)) = N3.frac (26597617932154055556432123275173495089659229920047161371306110793353369964491740490578010950053563597477802012116587950907316) (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26597617932154055556432123275173495089659229920047161371306110793353369964491740490578010950053563597477802012116587950907316 : Int) * 26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 = (26597617932154055556432123275173495089659229920047161371306110793353369964491740490578010950053563597477802012116587950907316 : Int) * 26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P04LogY ^ 2) * q11EdgeS000G028082P04LogH1)) = q11EdgeS000G028082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 0 5 q11EdgeS000G028082P04LogH1 q11EdgeS000G028082P04LogH0 q11EdgeS000G028082P04LogH1_exact hBridge32
theorem q11EdgeS000G028082P04LogP0_exact : (q11EdgeS000G028082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P04LogP0 := by
  have hBridge1 : q11EdgeS000G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082P04LogP1_exact : (q11EdgeS000G028082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P04LogP1 := by
  have hBridge1 : q11EdgeS000G028082P04LogP1 = N3.frac (119552283085548002569929) (3434572337116327222013641) := rfl
  have hBridge2 : q11EdgeS000G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt4 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge8 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge10 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119552283085548002569929 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1 * 3434572337116327222013641 := rfl
  have hBridge15 : (q11EdgeS000G028082P04LogP0 * (q11EdgeS000G028082P04LogY ^ 2)) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119552283085548002569929 : Int) * 3434572337116327222013641 = (119552283085548002569929 : Int) * 3434572337116327222013641 := rfl
  have hBridge19 : (q11EdgeS000G028082P04LogP0 * (q11EdgeS000G028082P04LogY ^ 2)) = q11EdgeS000G028082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 0 q11EdgeS000G028082P04LogP0 q11EdgeS000G028082P04LogP1 q11EdgeS000G028082P04LogP0_exact hBridge19
theorem q11EdgeS000G028082P04LogP2_exact : (q11EdgeS000G028082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P04LogP2 := by
  have hBridge1 : q11EdgeS000G028082P04LogP2 = N3.frac (14292748390967007033968218939518578788535065041) (11796287138884710086549749653079444923270790076881) := rfl
  have hBridge2 : q11EdgeS000G028082P04LogP1 = N3.frac (119552283085548002569929) (3434572337116327222013641) := rfl
  have hBridge3 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt4 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge8 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge10 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge9.trans hBridge8
  have hInt11 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11796287138884710086549749653079444923270790076881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119552283085548002569929 : Int) * (119552283085548002569929 : Int) * (11796287138884710086549749653079444923270790076881 : Int) = (14292748390967007033968218939518578788535065041 : Int) * 3434572337116327222013641 * 3434572337116327222013641 := rfl
  have hBridge15 : (q11EdgeS000G028082P04LogP1 * (q11EdgeS000G028082P04LogY ^ 2)) = N3.frac (14292748390967007033968218939518578788535065041) (11796287138884710086549749653079444923270790076881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11796287138884710086549749653079444923270790076881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11796287138884710086549749653079444923270790076881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14292748390967007033968218939518578788535065041 : Int) * 11796287138884710086549749653079444923270790076881 = (14292748390967007033968218939518578788535065041 : Int) * 11796287138884710086549749653079444923270790076881 := rfl
  have hBridge19 : (q11EdgeS000G028082P04LogP1 * (q11EdgeS000G028082P04LogY ^ 2)) = q11EdgeS000G028082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 1 q11EdgeS000G028082P04LogP1 q11EdgeS000G028082P04LogP2 q11EdgeS000G028082P04LogP1_exact hBridge19
theorem q11EdgeS000G028082P04LogP3_exact : (q11EdgeS000G028082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P04LogP3 := by
  have hBridge1 : q11EdgeS000G028082P04LogP3 = N3.frac (1708730701707398344669753221054647628721587560424678014568599165752089) (40515201487894531608470345588247246669009763866433336712484070002020733721) := rfl
  have hBridge2 : q11EdgeS000G028082P04LogP2 = N3.frac (14292748390967007033968218939518578788535065041) (11796287138884710086549749653079444923270790076881) := rfl
  have hBridge3 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt4 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge8 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge10 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge9.trans hBridge8
  have hInt11 : (11796287138884710086549749653079444923270790076881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40515201487894531608470345588247246669009763866433336712484070002020733721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14292748390967007033968218939518578788535065041 : Int) * (119552283085548002569929 : Int) * (40515201487894531608470345588247246669009763866433336712484070002020733721 : Int) = (1708730701707398344669753221054647628721587560424678014568599165752089 : Int) * 11796287138884710086549749653079444923270790076881 * 3434572337116327222013641 := rfl
  have hBridge15 : (q11EdgeS000G028082P04LogP2 * (q11EdgeS000G028082P04LogY ^ 2)) = N3.frac (1708730701707398344669753221054647628721587560424678014568599165752089) (40515201487894531608470345588247246669009763866433336712484070002020733721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40515201487894531608470345588247246669009763866433336712484070002020733721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40515201487894531608470345588247246669009763866433336712484070002020733721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1708730701707398344669753221054647628721587560424678014568599165752089 : Int) * 40515201487894531608470345588247246669009763866433336712484070002020733721 = (1708730701707398344669753221054647628721587560424678014568599165752089 : Int) * 40515201487894531608470345588247246669009763866433336712484070002020733721 := rfl
  have hBridge19 : (q11EdgeS000G028082P04LogP2 * (q11EdgeS000G028082P04LogY ^ 2)) = q11EdgeS000G028082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 2 q11EdgeS000G028082P04LogP2 q11EdgeS000G028082P04LogP3 q11EdgeS000G028082P04LogP2_exact hBridge19
theorem q11EdgeS000G028082P04LogP4_exact : (q11EdgeS000G028082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P04LogP4 := by
  have hBridge1 : q11EdgeS000G028082P04LogP4 = N3.frac (204282656567489968556670975721687360847779385206794604633634442742504518703212195214100331681) (139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161) := rfl
  have hBridge2 : q11EdgeS000G028082P04LogP3 = N3.frac (1708730701707398344669753221054647628721587560424678014568599165752089) (40515201487894531608470345588247246669009763866433336712484070002020733721) := rfl
  have hBridge3 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt4 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge8 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge10 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge9.trans hBridge8
  have hInt11 : (40515201487894531608470345588247246669009763866433336712484070002020733721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1708730701707398344669753221054647628721587560424678014568599165752089 : Int) * (119552283085548002569929 : Int) * (139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161 : Int) = (204282656567489968556670975721687360847779385206794604633634442742504518703212195214100331681 : Int) * 40515201487894531608470345588247246669009763866433336712484070002020733721 * 3434572337116327222013641 := rfl
  have hBridge15 : (q11EdgeS000G028082P04LogP3 * (q11EdgeS000G028082P04LogY ^ 2)) = N3.frac (204282656567489968556670975721687360847779385206794604633634442742504518703212195214100331681) (139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204282656567489968556670975721687360847779385206794604633634442742504518703212195214100331681 : Int) * 139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161 = (204282656567489968556670975721687360847779385206794604633634442742504518703212195214100331681 : Int) * 139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161 := rfl
  have hBridge19 : (q11EdgeS000G028082P04LogP3 * (q11EdgeS000G028082P04LogY ^ 2)) = q11EdgeS000G028082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 3 q11EdgeS000G028082P04LogP3 q11EdgeS000G028082P04LogP4 q11EdgeS000G028082P04LogP3_exact hBridge19
theorem q11EdgeS000G028082P04LogP5_exact : (q11EdgeS000G028082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P04LogP5 := by
  have hBridge1 : q11EdgeS000G028082P04LogP5 = N3.frac (24422457987424342549575785167284312635512635293074830517877068699609807148032523740111660566124046532023839296620649) (477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201) := rfl
  have hBridge2 : q11EdgeS000G028082P04LogP4 = N3.frac (204282656567489968556670975721687360847779385206794604633634442742504518703212195214100331681) (139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161) := rfl
  have hBridge3 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt4 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge8 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge10 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge9.trans hBridge8
  have hInt11 : (139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204282656567489968556670975721687360847779385206794604633634442742504518703212195214100331681 : Int) * (119552283085548002569929 : Int) * (477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201 : Int) = (24422457987424342549575785167284312635512635293074830517877068699609807148032523740111660566124046532023839296620649 : Int) * 139152390263016819474434069196724902003128232196878041140574440678967847867273277516063217890688161 * 3434572337116327222013641 := rfl
  have hBridge15 : (q11EdgeS000G028082P04LogP4 * (q11EdgeS000G028082P04LogY ^ 2)) = N3.frac (24422457987424342549575785167284312635512635293074830517877068699609807148032523740111660566124046532023839296620649) (477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24422457987424342549575785167284312635512635293074830517877068699609807148032523740111660566124046532023839296620649 : Int) * 477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201 = (24422457987424342549575785167284312635512635293074830517877068699609807148032523740111660566124046532023839296620649 : Int) * 477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201 := rfl
  have hBridge19 : (q11EdgeS000G028082P04LogP4 * (q11EdgeS000G028082P04LogY ^ 2)) = q11EdgeS000G028082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 4 q11EdgeS000G028082P04LogP4 q11EdgeS000G028082P04LogP5 q11EdgeS000G028082P04LogP4_exact hBridge19
theorem q11EdgeS000G028082P04LogP6_exact : (q11EdgeS000G028082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P04LogP6 := by
  have hBridge1 : q11EdgeS000G028082P04LogP6 = N3.frac (2919760610957457940247986487860938979240868801150111289372592783626047244828524239401466110656350265113882258096292957036463580377007863921) (1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841) := rfl
  have hBridge2 : q11EdgeS000G028082P04LogP5 = N3.frac (24422457987424342549575785167284312635512635293074830517877068699609807148032523740111660566124046532023839296620649) (477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201) := rfl
  have hBridge3 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hInt4 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge8 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge10 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge9.trans hBridge8
  have hInt11 : (477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24422457987424342549575785167284312635512635293074830517877068699609807148032523740111660566124046532023839296620649 : Int) * (119552283085548002569929 : Int) * (1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841 : Int) = (2919760610957457940247986487860938979240868801150111289372592783626047244828524239401466110656350265113882258096292957036463580377007863921 : Int) * 477928950240972933328468906497729387145241648253268724813623354059312817524947946091015126811597216956203328792665619204201 * 3434572337116327222013641 := rfl
  have hBridge15 : (q11EdgeS000G028082P04LogP5 * (q11EdgeS000G028082P04LogY ^ 2)) = N3.frac (2919760610957457940247986487860938979240868801150111289372592783626047244828524239401466110656350265113882258096292957036463580377007863921) (1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2919760610957457940247986487860938979240868801150111289372592783626047244828524239401466110656350265113882258096292957036463580377007863921 : Int) * 1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841 = (2919760610957457940247986487860938979240868801150111289372592783626047244828524239401466110656350265113882258096292957036463580377007863921 : Int) * 1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841 := rfl
  have hBridge19 : (q11EdgeS000G028082P04LogP5 * (q11EdgeS000G028082P04LogY ^ 2)) = q11EdgeS000G028082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04LogY ^ 2) 5 q11EdgeS000G028082P04LogP5 q11EdgeS000G028082P04LogP6 q11EdgeS000G028082P04LogP5_exact hBridge19
def q11EdgeS000G028082P04LogPositive : QI := ⟨((1109111969053 : Rat) / 1099511627776), ((138638996321 : Rat) / 137438953472)⟩
theorem q11EdgeS000G028082P04LogPositive_exact : logPos q11EdgeS000G028082P04LogArgument q11EdgeS000G028082P04LogK = q11EdgeS000G028082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082P04LogArgument q11EdgeS000G028082P04LogK q11EdgeS000G028082P04LogDown q11EdgeS000G028082P04LogUp q11EdgeS000G028082P04LogY q11EdgeS000G028082P04LogH0 q11EdgeS000G028082P04LogP6 q11EdgeS000G028082P04LogPositive
    q11EdgeS000G028082P04LogDown_exact q11EdgeS000G028082P04LogUp_exact q11EdgeS000G028082P04LogY_exact q11EdgeS000G028082P04LogH0_exact q11EdgeS000G028082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P04LogDown = N3.frac (753748293853) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082P04LogUp = N3.frac (376874146927) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082P04LogY = N3.frac (-345763333923) (1853259921629) := rfl
  have hBridge7 : q11EdgeS000G028082P04LogH0 = N3.frac (26597617932154055556432123275173495089659229920047161371306110793353369964491740490578010950053563597477802012116587950907316) (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055) := rfl
  have hBridge8 : q11EdgeS000G028082P04LogP6 = N3.frac (2919760610957457940247986487860938979240868801150111289372592783626047244828524239401466110656350265113882258096292957036463580377007863921) (1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753748293853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753748293852 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853259921629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853259921628 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345763333923 : Int) * 1 < (0 : Int) * 1853259921629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345763333922 rfl
  have hBridge16 : q11EdgeS000G028082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082P04LogY) = N3.frac (345763333923) (1853259921629) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345763333923) (1853259921629))
  have hInt18 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345763333923 : Int) * (26597617932154055556432123275173495089659229920047161371306110793353369964491740490578010950053563597477802012116587950907316 : Int) * (48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 : Int) = (-9196481050631755470037333810477713598444845139124299249135181376892675707969916320219184635404520784890834417695549091676964632931680668 : Int) * 1853259921629 * 26286092263253511333065789857375116292988290653929779864749284473262204963872137035005831974637846932591183083596609056231055 := rfl
  have hBridge22 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0) = N3.frac (-9196481050631755470037333810477713598444845139124299249135181376892675707969916320219184635404520784890834417695549091676964632931680668) (48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9196481050631755470037333810477713598444845139124299249135181376892675707969916320219184635404520784890834417695549091676964632931680668 : Int) * (48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 : Int) = (-18392962101263510940074667620955427196889690278248598498270362753785351415939832640438369270809041569781668835391098183353929265863361336 : Int) * 1 * 48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) = N3.frac (-18392962101263510940074667620955427196889690278248598498270362753785351415939832640438369270809041569781668835391098183353929265863361336) (48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3042091971682359458294715558598115211279236157335805095132782557552678166760927822139790492504656357574192789806987546465535669185427259917765646592234010734989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345763333923 : Int) * (2919760610957457940247986487860938979240868801150111289372592783626047244828524239401466110656350265113882258096292957036463580377007863921 : Int) * (3042091971682359458294715558598115211279236157335805095132782557552678166760927822139790492504656357574192789806987546465535669185427259917765646592234010734989 : Int) = (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083 : Int) * 1853259921629 * 1641481551604691267877132681543270019590802619538865130102188397090146571507939942473561035202890175938561652594888370751827683852732304771186505841 := rfl
  have hBridge32 : ((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) = N3.frac (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083) (3042091971682359458294715558598115211279236157335805095132782557552678166760927822139790492504656357574192789806987546465535669185427259917765646592234010734989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853259921629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345763333923 : Int) * (-345763333923 : Int) * (3434572337116327222013641 : Int) = (119552283085548002569929 : Int) * 1853259921629 * 1853259921629 := rfl
  have hBridge37 : (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) = N3.frac (119552283085548002569929) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082P04LogY ^ 2) = (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogY) := pow_two q11EdgeS000G028082P04LogY
  have hBridge39 : (q11EdgeS000G028082P04LogY ^ 2) = N3.frac (119552283085548002569929) (3434572337116327222013641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3434572337116327222013641 - (119552283085548002569929 : Int) * 1) * (3434572337116327222013641 : Int) = (3315020054030779219443712 : Int) * 1 * 3434572337116327222013641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2)) = N3.frac (3315020054030779219443712) (3434572337116327222013641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3042091971682359458294715558598115211279236157335805095132782557552678166760927822139790492504656357574192789806987546465535669185427259917765646592234010734989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3434572337116327222013641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2936201338184683222674009770731874766334899977586287576082283031822983440536352130795527448027818388111371434744090480914217090042624318463267208668189135208448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3315020054030779219443712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083 : Int) * 3434572337116327222013641 * (2936201338184683222674009770731874766334899977586287576082283031822983440536352130795527448027818388111371434744090480914217090042624318463267208668189135208448 : Int) = (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083 : Int) * 3042091971682359458294715558598115211279236157335805095132782557552678166760927822139790492504656357574192789806987546465535669185427259917765646592234010734989 * (3315020054030779219443712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))) = N3.frac (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083) (2936201338184683222674009770731874766334899977586287576082283031822983440536352130795527448027818388111371434744090480914217090042624318463267208668189135208448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2936201338184683222674009770731874766334899977586287576082283031822983440536352130795527448027818388111371434744090480914217090042624318463267208668189135208448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1468100669092341611337004885365937383167449988793143788041141515911491720268176065397763724013909194055685717372045240457108545021312159231633604334094567604224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083 : Int) * (1468100669092341611337004885365937383167449988793143788041141515911491720268176065397763724013909194055685717372045240457108545021312159231633604334094567604224 : Int) = (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083 : Int) * 1 * 2936201338184683222674009770731874766334899977586287576082283031822983440536352130795527448027818388111371434744090480914217090042624318463267208668189135208448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2)))) = N3.frac (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083) (1468100669092341611337004885365937383167449988793143788041141515911491720268176065397763724013909194055685717372045240457108545021312159231633604334094567604224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G028082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G028082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G028082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((376874146927 : Int) * 1099511627776 - (753748293853 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G028082P04LogUp - q11EdgeS000G028082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753748293853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753748293853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753748293853 : Int) = (1 : Int) * 1099511627776 * (753748293853 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082P04LogUp - q11EdgeS000G028082P04LogDown) / q11EdgeS000G028082P04LogDown) = N3.frac (1) (753748293853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1468100669092341611337004885365937383167449988793143788041141515911491720268176065397763724013909194055685717372045240457108545021312159231633604334094567604224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18392962101263510940074667620955427196889690278248598498270362753785351415939832640438369270809041569781668835391098183353929265863361336 : Int) * 1468100669092341611337004885365937383167449988793143788041141515911491720268176065397763724013909194055685717372045240457108545021312159231633604334094567604224 - (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083 : Int) * 48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595) * (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 : Int) = (-30486519164883358231359122840096078756249129015019271852470043713285473943780909349525925645951892352449765845163122001189052609552525795193337830174071874624181 : Int) * 48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 * 1468100669092341611337004885365937383167449988793143788041141515911491720268176065397763724013909194055685717372045240457108545021312159231633604334094567604224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))))) = N3.frac (-30486519164883358231359122840096078756249129015019271852470043713285473943780909349525925645951892352449765845163122001189052609552525795193337830174071874624181) (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-30486519164883358231359122840096078756249129015019271852470043713285473943780909349525925645951892352449765845163122001189052609552525795193337830174071874624181 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320) * (7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 : Int) = (7767731016794632260151265921078721669336446244659862538714152470195519763063322300213327411468480474090194948886177119494438890788158924687584346253830414670149061649385788763 : Int) * 80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))))) + ((q11EdgeS000G028082P04LogK : Rat) * L2.lo)) = N3.frac (7767731016794632260151265921078721669336446244659862538714152470195519763063322300213327411468480474090194948886177119494438890788158924687584346253830414670149061649385788763) (7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1468100669092341611337004885365937383167449988793143788041141515911491720268176065397763724013909194055685717372045240457108545021312159231633604334094567604224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18392962101263510940074667620955427196889690278248598498270362753785351415939832640438369270809041569781668835391098183353929265863361336 : Int) * 1468100669092341611337004885365937383167449988793143788041141515911491720268176065397763724013909194055685717372045240457108545021312159231633604334094567604224 + (1009546163101706022541192333430653830267587284340698616195947879809193060274219161463468720474639705417020848829053811992231849428923520284513667092083 : Int) * 48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595) * (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 : Int) = (-30486519053833280290171460360564922078877207685584670574993195931731207164769672719361817884970333100239398249290828629993133290407022358011750598877568494495051 : Int) * 48714961287729865649676569027379991108798240539516576993014481162651740517313411457871656594875278521951234007402642255000916643415988595 * 1468100669092341611337004885365937383167449988793143788041141515911491720268176065397763724013909194055685717372045240457108545021312159231633604334094567604224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))))) = N3.frac (-30486519053833280290171460360564922078877207685584670574993195931731207164769672719361817884970333100239398249290828629993133290407022358011750598877568494495051) (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753748293853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-30486519053833280290171460360564922078877207685584670574993195931731207164769672719361817884970333100239398249290828629993133290407022358011750598877568494495051 : Int) * 753748293853 + (1 : Int) * 80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320) * (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 : Int) = (-30486519053726154957406426981212430734518764887311616253851658603687757197641098110896236202285532871457148243556084684690790956767743443741801791331183092065611 : Int) * 80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 * 753748293853 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))))) + ((q11EdgeS000G028082P04LogUp - q11EdgeS000G028082P04LogDown) / q11EdgeS000G028082P04LogDown)) = N3.frac (-30486519053726154957406426981212430734518764887311616253851658603687757197641098110896236202285532871457148243556084684690790956767743443741801791331183092065611) (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30486519053726154957406426981212430734518764887311616253851658603687757197641098110896236202285532871457148243556084684690790956767743443741801791331183092065611 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320) * (7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 : Int) = (7767731027395409244758408076962873662036778377485514538260852433609231555324859547430501324746665254991757793281678001437606298939376130488767854058246415043421928516141312677 : Int) * 80745536800078788623535268695126556074209749383622908342262783375132044614749683596877004820765005673062714455462488225140969976172168757739848238375201218232320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))))) + ((q11EdgeS000G028082P04LogUp - q11EdgeS000G028082P04LogDown) / q11EdgeS000G028082P04LogDown)) + ((q11EdgeS000G028082P04LogK : Rat) * L2.hi)) = N3.frac (7767731027395409244758408076962873662036778377485514538260852433609231555324859547430501324746665254991757793281678001437606298939376130488767854058246415043421928516141312677) (7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109111969053 : Int) * 7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 ≤ (7767731016794632260151265921078721669336446244659862538714152470195519763063322300213327411468480474090194948886177119494438890788158924687584346253830414670149061649385788763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6155926556517442030469571053985515986375162595187234441939028338893749692729534769939778275990875295855433162188072101306881208415768914531668334629588794675143993407819481088 rfl
  have hInt115 : (7767731016794632260151265921078721669336446244659862538714152470195519763063322300213327411468480474090194948886177119494438890788158924687584346253830414670149061649385788763 : Int) * 1099511627776 < ((1109111969053 : Int)+1) * 7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1544567904549642150699487621315707394115116543723336498294467695264198287650493344081237350989429963187565576621750765623219230290835924577737968621220037324856006592180518911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))))) + ((q11EdgeS000G028082P04LogK : Rat) * L2.lo))) = N3.frac (1109111969053) 1099511627776 := root129_rdn_cert (1109111969053 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109111970568 : Int)-1) * 7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 < (7767731027395409244758408076962873662036778377485514538260852433609231555324859547430501324746665254991757793281678001437606298939376130488767854058246415043421928516141312677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3284870536707759432128630623269571063063018714684121830515931051369686401175985713102927787395992968413116040291854426750617712813711396209561624381690599955646991929654116351 rfl
  have hInt119 : (7767731027395409244758408076962873662036778377485514538260852433609231555324859547430501324746665254991757793281678001437606298939376130488767854058246415043421928516141312677 : Int) * 1099511627776 ≤ (1109111970568 : Int) * 7700494461067084181169058675301223380490279138910570940233496034157947980380028114021015626980305259042998738809822866930100438706604839109406303250808832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4415623924359324749040428052031652317427260424226449109717564982788261579204042400918087839584312290629882698517968440179482725892893442899844678869118232044353008070345883648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))))) + ((q11EdgeS000G028082P04LogUp - q11EdgeS000G028082P04LogDown) / q11EdgeS000G028082P04LogDown)) + ((q11EdgeS000G028082P04LogK : Rat) * L2.hi))) = N3.frac (1109111970568) 1099511627776 := root129_rup_cert (1109111970568 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082P04LogPositive.lo = N3.frac (1109111969053) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G028082P04LogPositive.hi = N3.frac (138638996321) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109111969053 : Int) * 1099511627776 = (1109111969053 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))))) + ((q11EdgeS000G028082P04LogK : Rat) * L2.lo))) = q11EdgeS000G028082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109111970568 : Int) * 137438953472 = (138638996321 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082P04LogY * q11EdgeS000G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P04LogY) * q11EdgeS000G028082P04LogP6) / ((1 : Rat) - (q11EdgeS000G028082P04LogY ^ 2))))) + ((q11EdgeS000G028082P04LogUp - q11EdgeS000G028082P04LogDown) / q11EdgeS000G028082P04LogDown)) + ((q11EdgeS000G028082P04LogK : Rat) * L2.hi))) = q11EdgeS000G028082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082P04LogValue : QI := ⟨((1109111969053 : Rat) / 1099511627776), ((138638996321 : Rat) / 137438953472)⟩
theorem q11EdgeS000G028082P04LogValue_exact : logI q11EdgeS000G028082P04LogArgument = q11EdgeS000G028082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082P04LogArgument q11EdgeS000G028082P04LogK q11EdgeS000G028082P04LogPositive q11EdgeS000G028082P04LogValue q11EdgeS000G028082P04LogK_exact q11EdgeS000G028082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P04LogArgument = N3.frac (68618557300320186875714656584647489544678761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (68618557300320186875714656584647489544678761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68618557300320186875714656584647489544678760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P04LogPositive.lo = N3.frac (1109111969053) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082P04LogPositive.hi = N3.frac (138638996321) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G028082P04LogValue.lo = N3.frac (1109111969053) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082P04LogValue.hi = N3.frac (138638996321) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109111969053 : Int) * 1099511627776 = (1109111969053 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082P04LogPositive.lo = q11EdgeS000G028082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138638996321 : Int) * 137438953472 = (138638996321 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G028082P04LogPositive.hi = q11EdgeS000G028082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082P04AtanMagnitude : Rat := ((8279848620820271116819 : Rat) / 250328018050000000000)
def q11EdgeS000G028082P04AtanReduced : Rat := ((250328018050000000000 : Rat) / 8279848620820271116819)
def q11EdgeS000G028082P04AtanRatio : Rat := ((250328018050000000000 : Rat) / 8279848620820271116819)
def q11EdgeS000G028082P04AtanDown : Rat := ((33241980525 : Rat) / 1099511627776)
def q11EdgeS000G028082P04AtanUp : Rat := ((16620990263 : Rat) / 549755813888)
def q11EdgeS000G028082P04AtanIndex : Nat := 0
theorem q11EdgeS000G028082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082P04AtanArgument = q11EdgeS000G028082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082P04AtanArgument = N3.frac (8279848620820271116819) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (8279848620820271116819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279848620820271116819 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082P04AtanMagnitude = N3.frac (8279848620820271116819) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8279848620820271116819 : Int) * 250328018050000000000 = (8279848620820271116819 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082P04AtanArgument = q11EdgeS000G028082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082P04AtanMagnitude = q11EdgeS000G028082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G028082P04AtanMagnitude = N3.frac (8279848620820271116819) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (8279848620820271116819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8029520602770271116818 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (8279848620820271116819 : Int) = (250328018050000000000 : Int) * 1 * (8279848620820271116819 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082P04AtanMagnitude) = N3.frac (250328018050000000000) (8279848620820271116819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082P04AtanReduced = N3.frac (250328018050000000000) (8279848620820271116819) := rfl
  have hInt14 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 8279848620820271116819 = (250328018050000000000 : Int) * 8279848620820271116819 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082P04AtanMagnitude) = q11EdgeS000G028082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082P04AtanIndex_exact : atIdx q11EdgeS000G028082P04AtanReduced = q11EdgeS000G028082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G028082P04AtanReduced = N3.frac (250328018050000000000) (8279848620820271116819) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8279848620820271116819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8279848620820271116818 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 8279848620820271116819 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6277224476420271116818 rfl
  have hBridge13 : q11EdgeS000G028082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082P04AtanIndex]
theorem q11EdgeS000G028082P04AtanRatio_exact : (q11EdgeS000G028082P04AtanReduced - (q11EdgeS000G028082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082P04AtanReduced * ((q11EdgeS000G028082P04AtanIndex : Rat) / 4)) = q11EdgeS000G028082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G028082P04AtanReduced = N3.frac (250328018050000000000) (8279848620820271116819) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 8279848620820271116819) * (8279848620820271116819 : Int) = (250328018050000000000 : Int) * 8279848620820271116819 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082P04AtanReduced - ((q11EdgeS000G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (8279848620820271116819) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8279848620820271116819 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082P04AtanReduced * ((q11EdgeS000G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082P04AtanReduced * ((q11EdgeS000G028082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (8279848620820271116819 : Int) = (250328018050000000000 : Int) * 8279848620820271116819 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P04AtanReduced - ((q11EdgeS000G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P04AtanReduced * ((q11EdgeS000G028082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (8279848620820271116819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082P04AtanRatio = N3.frac (250328018050000000000) (8279848620820271116819) := rfl
  have hInt35 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8279848620820271116819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 8279848620820271116819 = (250328018050000000000 : Int) * 8279848620820271116819 := rfl
  have hBridge38 : ((q11EdgeS000G028082P04AtanReduced - ((q11EdgeS000G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P04AtanReduced * ((q11EdgeS000G028082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082P04AtanDown_exact : rdn q11EdgeS000G028082P04AtanRatio = q11EdgeS000G028082P04AtanDown := by
  have hBridge1 : q11EdgeS000G028082P04AtanRatio = N3.frac (250328018050000000000) (8279848620820271116819) := rfl
  have hInt2 : 0 < (8279848620820271116819 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33241980525 : Int) * 8279848620820271116819 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 839847366282802050025 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((33241980525 : Int)+1) * 8279848620820271116819 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7440001254537469066793 rfl
  have hBridge5 : (rdn q11EdgeS000G028082P04AtanRatio) = N3.frac (33241980525) 1099511627776 := root129_rdn_cert (33241980525 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33241980525 : Int) * 1099511627776 = (33241980525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082P04AtanRatio) = q11EdgeS000G028082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082P04AtanUp_exact : rup q11EdgeS000G028082P04AtanRatio = q11EdgeS000G028082P04AtanUp := by
  have hBridge1 : q11EdgeS000G028082P04AtanRatio = N3.frac (250328018050000000000) (8279848620820271116819) := rfl
  have hInt2 : 0 < (8279848620820271116819 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33241980526 : Int)-1) * 8279848620820271116819 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839847366282802050024 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (33241980526 : Int) * 8279848620820271116819 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7440001254537469066794 rfl
  have hBridge5 : (rup q11EdgeS000G028082P04AtanRatio) = N3.frac (33241980526) 1099511627776 := root129_rup_cert (33241980526 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P04AtanUp = N3.frac (16620990263) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33241980526 : Int) * 549755813888 = (16620990263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082P04AtanRatio) = q11EdgeS000G028082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082P04AtanH0 : Rat := ((198772692059223751617891040145831621043712226531593961579484615202920095563151673374974056059161551605727437917555959040577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G028082P04AtanH1 : Rat := ((164380858917981529688952049042218131048438272332994629726525948573121785475381334697921184152407477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G028082P04AtanH2 : Rat := ((135958461974812393301269405880410878653644420371019202004397464009293125877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G028082P04AtanH3 : Rat := ((16065097205161661600694156411185712028424578677111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G028082P04AtanH4 : Rat := ((13288238752337900608287311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G028082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P04AtanP1 : Rat := ((1105029269224479275625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G028082P04AtanP2 : Rat := ((1221089685842786700749477481435124719140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G028082P04AtanP3 : Rat := ((1349339843204403565003264429657843288945601334337344072509765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G028082P04AtanP4 : Rat := ((1491060020871635519591026866400608889630035051350496077409029740738457788238525390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G028082P04AtanP5 : Rat := ((1647664965233620214446769719684839709682301647841301985777186585848660452959625066923707027530670166015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G028082P04AtanP6 : Rat := ((1820718012458884397662071057390041361568443133475287734141772204561087902404957548573741077797005229312161507666110992431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G028082P04AtanH6_exact : hsum (-q11EdgeS000G028082P04AtanDown ^ 2) 6 0 = q11EdgeS000G028082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge8 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (-1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082P04AtanH5_exact : hsum (-q11EdgeS000G028082P04AtanDown ^ 2) 5 1 = q11EdgeS000G028082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge8 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (-1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1105029269224479275625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH6)) = q11EdgeS000G028082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P04AtanDown ^ 2) 5 0 q11EdgeS000G028082P04AtanH6 q11EdgeS000G028082P04AtanH5 q11EdgeS000G028082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec5cd5854baee390 : q11EdgeS000G028082P04AtanH4 = N3.frac (13288238752337900608287311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanH4_exact : hsum (-q11EdgeS000G028082P04AtanDown ^ 2) 4 2 = q11EdgeS000G028082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge8 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (-1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P04AtanH4 = N3.frac (13288238752337900608287311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec5cd5854baee390
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1105029269224479275625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1105029269224479275625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH5) = N3.frac (-1105029269224479275625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1105029269224479275625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288238752337900608287311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH5)) = N3.frac (13288238752337900608287311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288238752337900608287311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288238752337900608287311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH5)) = q11EdgeS000G028082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P04AtanDown ^ 2) 4 1 q11EdgeS000G028082P04AtanH5 q11EdgeS000G028082P04AtanH4 q11EdgeS000G028082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3569fc65eeaf4574 : q11EdgeS000G028082P04AtanH3 = N3.frac (16065097205161661600694156411185712028424578677111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanH3_exact : hsum (-q11EdgeS000G028082P04AtanDown ^ 2) 3 3 = q11EdgeS000G028082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge8 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (-1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P04AtanH3 = N3.frac (16065097205161661600694156411185712028424578677111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3569fc65eeaf4574
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P04AtanH4 = N3.frac (13288238752337900608287311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec5cd5854baee390
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1105029269224479275625 : Int) * (13288238752337900608287311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1631543639752928506625249813343026827239899375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH4) = N3.frac (-1631543639752928506625249813343026827239899375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1631543639752928506625249813343026827239899375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16065097205161661600694156411185712028424578677111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH4)) = N3.frac (16065097205161661600694156411185712028424578677111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16065097205161661600694156411185712028424578677111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16065097205161661600694156411185712028424578677111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH4)) = q11EdgeS000G028082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P04AtanDown ^ 2) 3 2 q11EdgeS000G028082P04AtanH4 q11EdgeS000G028082P04AtanH3 q11EdgeS000G028082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef93c3e684aee286 : q11EdgeS000G028082P04AtanH2 = N3.frac (135958461974812393301269405880410878653644420371019202004397464009293125877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanH2_exact : hsum (-q11EdgeS000G028082P04AtanDown ^ 2) 2 4 = q11EdgeS000G028082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge8 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (-1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P04AtanH2 = N3.frac (135958461974812393301269405880410878653644420371019202004397464009293125877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef93c3e684aee286
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P04AtanH3 = N3.frac (16065097205161661600694156411185712028424578677111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3569fc65eeaf4574
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1105029269224479275625 : Int) * (16065097205161661600694156411185712028424578677111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-17752402624640015328900335358769413014367937680691554193242698047719375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH3) = N3.frac (-17752402624640015328900335358769413014367937680691554193242698047719375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-17752402624640015328900335358769413014367937680691554193242698047719375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135958461974812393301269405880410878653644420371019202004397464009293125877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH3)) = N3.frac (135958461974812393301269405880410878653644420371019202004397464009293125877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135958461974812393301269405880410878653644420371019202004397464009293125877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135958461974812393301269405880410878653644420371019202004397464009293125877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH3)) = q11EdgeS000G028082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P04AtanDown ^ 2) 2 3 q11EdgeS000G028082P04AtanH3 q11EdgeS000G028082P04AtanH2 q11EdgeS000G028082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e33dc3a59fd0f3f1 : q11EdgeS000G028082P04AtanH1 = N3.frac (164380858917981529688952049042218131048438272332994629726525948573121785475381334697921184152407477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanH1_exact : hsum (-q11EdgeS000G028082P04AtanDown ^ 2) 1 5 = q11EdgeS000G028082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge8 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (-1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P04AtanH1 = N3.frac (164380858917981529688952049042218131048438272332994629726525948573121785475381334697921184152407477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e33dc3a59fd0f3f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P04AtanH2 = N3.frac (135958461974812393301269405880410878653644420371019202004397464009293125877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef93c3e684aee286
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1105029269224479275625 : Int) * (135958461974812393301269405880410878653644420371019202004397464009293125877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-30047615976182218488207444279127258656658629489211186465418409729711136575995884615632180569625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH2) = N3.frac (-30047615976182218488207444279127258656658629489211186465418409729711136575995884615632180569625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-30047615976182218488207444279127258656658629489211186465418409729711136575995884615632180569625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164380858917981529688952049042218131048438272332994629726525948573121785475381334697921184152407477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH2)) = N3.frac (164380858917981529688952049042218131048438272332994629726525948573121785475381334697921184152407477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164380858917981529688952049042218131048438272332994629726525948573121785475381334697921184152407477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164380858917981529688952049042218131048438272332994629726525948573121785475381334697921184152407477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH2)) = q11EdgeS000G028082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P04AtanDown ^ 2) 1 4 q11EdgeS000G028082P04AtanH2 q11EdgeS000G028082P04AtanH1 q11EdgeS000G028082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_41246d80681b491c : q11EdgeS000G028082P04AtanH0 = N3.frac (198772692059223751617891040145831621043712226531593961579484615202920095563151673374974056059161551605727437917555959040577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanH0_exact : hsum (-q11EdgeS000G028082P04AtanDown ^ 2) 0 6 = q11EdgeS000G028082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge8 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (-1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P04AtanH0 = N3.frac (198772692059223751617891040145831621043712226531593961579484615202920095563151673374974056059161551605727437917555959040577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41246d80681b491c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P04AtanH1 = N3.frac (164380858917981529688952049042218131048438272332994629726525948573121785475381334697921184152407477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e33dc3a59fd0f3f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1105029269224479275625 : Int) * (164380858917981529688952049042218131048438272332994629726525948573121785475381334697921184152407477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-60548553468209785614736098400293279675119516256248908476155250709771332145098611508636143409061414837106324345597949375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH1) = N3.frac (-60548553468209785614736098400293279675119516256248908476155250709771332145098611508636143409061414837106324345597949375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-60548553468209785614736098400293279675119516256248908476155250709771332145098611508636143409061414837106324345597949375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198772692059223751617891040145831621043712226531593961579484615202920095563151673374974056059161551605727437917555959040577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH1)) = N3.frac (198772692059223751617891040145831621043712226531593961579484615202920095563151673374974056059161551605727437917555959040577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198772692059223751617891040145831621043712226531593961579484615202920095563151673374974056059161551605727437917555959040577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198772692059223751617891040145831621043712226531593961579484615202920095563151673374974056059161551605727437917555959040577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P04AtanDown ^ 2)) * q11EdgeS000G028082P04AtanH1)) = q11EdgeS000G028082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P04AtanDown ^ 2) 0 5 q11EdgeS000G028082P04AtanH1 q11EdgeS000G028082P04AtanH0 q11EdgeS000G028082P04AtanH1_exact hBridge33
theorem q11EdgeS000G028082P04AtanP0_exact : (q11EdgeS000G028082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf05f4bf2d3d727e : q11EdgeS000G028082P04AtanP1 = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanP1_exact : (q11EdgeS000G028082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G028082P04AtanP1 = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf05f4bf2d3d727e
  have hBridge2 : q11EdgeS000G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge10 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1105029269224479275625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P04AtanP0 * (q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1105029269224479275625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1105029269224479275625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P04AtanP0 * (q11EdgeS000G028082P04AtanDown ^ 2)) = q11EdgeS000G028082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04AtanDown ^ 2) 0 q11EdgeS000G028082P04AtanP0 q11EdgeS000G028082P04AtanP1 q11EdgeS000G028082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_592f2c811beda185 : q11EdgeS000G028082P04AtanP2 = N3.frac (1221089685842786700749477481435124719140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanP2_exact : (q11EdgeS000G028082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G028082P04AtanP2 = N3.frac (1221089685842786700749477481435124719140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_592f2c811beda185
  have hBridge2 : q11EdgeS000G028082P04AtanP1 = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf05f4bf2d3d727e
  have hBridge3 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge10 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1105029269224479275625 : Int) * (1105029269224479275625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1221089685842786700749477481435124719140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P04AtanP1 * (q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (1221089685842786700749477481435124719140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1221089685842786700749477481435124719140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1221089685842786700749477481435124719140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P04AtanP1 * (q11EdgeS000G028082P04AtanDown ^ 2)) = q11EdgeS000G028082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04AtanDown ^ 2) 1 q11EdgeS000G028082P04AtanP1 q11EdgeS000G028082P04AtanP2 q11EdgeS000G028082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_145a54f97a59c459 : q11EdgeS000G028082P04AtanP3 = N3.frac (1349339843204403565003264429657843288945601334337344072509765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanP3_exact : (q11EdgeS000G028082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G028082P04AtanP3 = N3.frac (1349339843204403565003264429657843288945601334337344072509765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_145a54f97a59c459
  have hBridge2 : q11EdgeS000G028082P04AtanP2 = N3.frac (1221089685842786700749477481435124719140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_592f2c811beda185
  have hBridge3 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge10 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1221089685842786700749477481435124719140625 : Int) * (1105029269224479275625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1349339843204403565003264429657843288945601334337344072509765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P04AtanP2 * (q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (1349339843204403565003264429657843288945601334337344072509765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1349339843204403565003264429657843288945601334337344072509765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1349339843204403565003264429657843288945601334337344072509765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P04AtanP2 * (q11EdgeS000G028082P04AtanDown ^ 2)) = q11EdgeS000G028082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04AtanDown ^ 2) 2 q11EdgeS000G028082P04AtanP2 q11EdgeS000G028082P04AtanP3 q11EdgeS000G028082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_97ed0a8ddbae46e6 : q11EdgeS000G028082P04AtanP4 = N3.frac (1491060020871635519591026866400608889630035051350496077409029740738457788238525390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanP4_exact : (q11EdgeS000G028082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G028082P04AtanP4 = N3.frac (1491060020871635519591026866400608889630035051350496077409029740738457788238525390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97ed0a8ddbae46e6
  have hBridge2 : q11EdgeS000G028082P04AtanP3 = N3.frac (1349339843204403565003264429657843288945601334337344072509765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_145a54f97a59c459
  have hBridge3 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge10 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1349339843204403565003264429657843288945601334337344072509765625 : Int) * (1105029269224479275625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1491060020871635519591026866400608889630035051350496077409029740738457788238525390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P04AtanP3 * (q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (1491060020871635519591026866400608889630035051350496077409029740738457788238525390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1491060020871635519591026866400608889630035051350496077409029740738457788238525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1491060020871635519591026866400608889630035051350496077409029740738457788238525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P04AtanP3 * (q11EdgeS000G028082P04AtanDown ^ 2)) = q11EdgeS000G028082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04AtanDown ^ 2) 3 q11EdgeS000G028082P04AtanP3 q11EdgeS000G028082P04AtanP4 q11EdgeS000G028082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_869486e8378dda07 : q11EdgeS000G028082P04AtanP5 = N3.frac (1647664965233620214446769719684839709682301647841301985777186585848660452959625066923707027530670166015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanP5_exact : (q11EdgeS000G028082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G028082P04AtanP5 = N3.frac (1647664965233620214446769719684839709682301647841301985777186585848660452959625066923707027530670166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_869486e8378dda07
  have hBridge2 : q11EdgeS000G028082P04AtanP4 = N3.frac (1491060020871635519591026866400608889630035051350496077409029740738457788238525390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97ed0a8ddbae46e6
  have hBridge3 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge10 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1491060020871635519591026866400608889630035051350496077409029740738457788238525390625 : Int) * (1105029269224479275625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1647664965233620214446769719684839709682301647841301985777186585848660452959625066923707027530670166015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P04AtanP4 * (q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (1647664965233620214446769719684839709682301647841301985777186585848660452959625066923707027530670166015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1647664965233620214446769719684839709682301647841301985777186585848660452959625066923707027530670166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1647664965233620214446769719684839709682301647841301985777186585848660452959625066923707027530670166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P04AtanP4 * (q11EdgeS000G028082P04AtanDown ^ 2)) = q11EdgeS000G028082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04AtanDown ^ 2) 4 q11EdgeS000G028082P04AtanP4 q11EdgeS000G028082P04AtanP5 q11EdgeS000G028082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_86990695b1cdf5eb : q11EdgeS000G028082P04AtanP6 = N3.frac (1820718012458884397662071057390041361568443133475287734141772204561087902404957548573741077797005229312161507666110992431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanP6_exact : (q11EdgeS000G028082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G028082P04AtanP6 = N3.frac (1820718012458884397662071057390041361568443133475287734141772204561087902404957548573741077797005229312161507666110992431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_86990695b1cdf5eb
  have hBridge2 : q11EdgeS000G028082P04AtanP5 = N3.frac (1647664965233620214446769719684839709682301647841301985777186585848660452959625066923707027530670166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_869486e8378dda07
  have hBridge3 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33241980525 : Int) * (33241980525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1105029269224479275625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P04AtanDown ^ 2) = (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanDown) := pow_two q11EdgeS000G028082P04AtanDown
  have hBridge10 : (q11EdgeS000G028082P04AtanDown ^ 2) = N3.frac (1105029269224479275625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1647664965233620214446769719684839709682301647841301985777186585848660452959625066923707027530670166015625 : Int) * (1105029269224479275625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1820718012458884397662071057390041361568443133475287734141772204561087902404957548573741077797005229312161507666110992431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P04AtanP5 * (q11EdgeS000G028082P04AtanDown ^ 2)) = N3.frac (1820718012458884397662071057390041361568443133475287734141772204561087902404957548573741077797005229312161507666110992431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1820718012458884397662071057390041361568443133475287734141772204561087902404957548573741077797005229312161507666110992431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1820718012458884397662071057390041361568443133475287734141772204561087902404957548573741077797005229312161507666110992431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P04AtanP5 * (q11EdgeS000G028082P04AtanDown ^ 2)) = q11EdgeS000G028082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P04AtanDown ^ 2) 5 q11EdgeS000G028082P04AtanP5 q11EdgeS000G028082P04AtanP6 q11EdgeS000G028082P04AtanP5_exact hBridge19
def q11EdgeS000G028082P04AtanSeries : QI := ⟨((7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Rat) / (77 * 2 ^ 520)), ((7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS000G028082P04AtanShifted : QI := ⟨((7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Rat) / (77 * 2 ^ 520)), ((7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS000G028082P04AtanPositive : QI := ⟨((38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571 : Rat) / (7343292236328125 * 2 ^ 520)), ((38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS000G028082P04AtanValue : QI := ⟨((423469242119 : Rat) / 274877906944), ((846938484239 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_869a4a9a8b37392c : q11EdgeS000G028082P04AtanSeries.lo = N3.frac (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11690ca53a3b37f0 : q11EdgeS000G028082P04AtanSeries.hi = N3.frac (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanSeries_exact : atser q11EdgeS000G028082P04AtanRatio = q11EdgeS000G028082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082P04AtanRatio q11EdgeS000G028082P04AtanDown q11EdgeS000G028082P04AtanUp q11EdgeS000G028082P04AtanH0 q11EdgeS000G028082P04AtanP6 q11EdgeS000G028082P04AtanSeries
    q11EdgeS000G028082P04AtanDown_exact q11EdgeS000G028082P04AtanUp_exact q11EdgeS000G028082P04AtanH0_exact q11EdgeS000G028082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P04AtanDown = N3.frac (33241980525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082P04AtanUp = N3.frac (16620990263) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082P04AtanH0 = N3.frac (198772692059223751617891040145831621043712226531593961579484615202920095563151673374974056059161551605727437917555959040577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41246d80681b491c
  have hBridge7 : q11EdgeS000G028082P04AtanP6 = N3.frac (1820718012458884397662071057390041361568443133475287734141772204561087902404957548573741077797005229312161507666110992431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_86990695b1cdf5eb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33241980525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33241980525 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (33241980525 : Int) * (198772692059223751617891040145831621043712226531593961579484615202920095563151673374974056059161551605727437917555959040577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (6607597958334538097899371198099727906664262008067634768032825818112588739841426833952048593898906546306373969713541746024558318762925 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanH0) = N3.frac (6607597958334538097899371198099727906664262008067634768032825818112588739841426833952048593898906546306373969713541746024558318762925) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33241980525 : Int) * (1820718012458884397662071057390041361568443133475287734141772204561087902404957548573741077797005229312161507666110992431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (60524272711674942510308921620925912270202670097555490427112169213006000224558699493140042434520557736118031983491499812901020050048828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanP6) = N3.frac (60524272711674942510308921620925912270202670097555490427112169213006000224558699493140042434520557736118031983491499812901020050048828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (60524272711674942510308921620925912270202670097555490427112169213006000224558699493140042434520557736118031983491499812901020050048828125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4655713285513457116177609355455839405400205392119653109777859170231230786504515345626157110347735210470617844883961524069309234619140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanP6) / (13 : Rat)) = N3.frac (4655713285513457116177609355455839405400205392119653109777859170231230786504515345626157110347735210470617844883961524069309234619140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((6607597958334538097899371198099727906664262008067634768032825818112588739841426833952048593898906546306373969713541746024558318762925 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (4655713285513457116177609355455839405400205392119653109777859170231230786504515345626157110347735210470617844883961524069309234619140625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanH0) - ((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanP6) / (13 : Rat))) = N3.frac (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((6607597958334538097899371198099727906664262008067634768032825818112588739841426833952048593898906546306373969713541746024558318762925 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (4655713285513457116177609355455839405400205392119653109777859170231230786504515345626157110347735210470617844883961524069309234619140625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (7988095777463531826269560090840533431616536914590927511107508367658187053398633482573774655547523900079976911657633875094251858089819329030635600950351152925 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanH0) + ((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanP6) / (13 : Rat))) = N3.frac (7988095777463531826269560090840533431616536914590927511107508367658187053398633482573774655547523900079976911657633875094251858089819329030635600950351152925) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16620990263 : Int) * 1099511627776 - (33241980525 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G028082P04AtanUp - q11EdgeS000G028082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((7988095777463531826269560090840533431616536914590927511107508367658187053398633482573774655547523900079976911657633875094251858089819329030635600950351152925 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 520 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Int) * ((77 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanH0) + ((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P04AtanUp - q11EdgeS000G028082P04AtanDown)) = N3.frac (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082P04AtanSeries.lo = N3.frac (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_869a4a9a8b37392c
  have hBridge52 : q11EdgeS000G028082P04AtanSeries.hi = N3.frac (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11690ca53a3b37f0
  have hInt53 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanH0) - ((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanP6) / (13 : Rat))) = q11EdgeS000G028082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanH0) + ((q11EdgeS000G028082P04AtanDown * q11EdgeS000G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P04AtanUp - q11EdgeS000G028082P04AtanDown)) = q11EdgeS000G028082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aba80fd6e7ab812c : q11EdgeS000G028082P04AtanShifted.lo = N3.frac (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d88dcfd3992bddf6 : q11EdgeS000G028082P04AtanShifted.hi = N3.frac (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanShifted_exact : atanS q11EdgeS000G028082P04AtanReduced = q11EdgeS000G028082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082P04AtanReduced q11EdgeS000G028082P04AtanRatio q11EdgeS000G028082P04AtanIndex q11EdgeS000G028082P04AtanSeries q11EdgeS000G028082P04AtanShifted
    q11EdgeS000G028082P04AtanIndex_exact q11EdgeS000G028082P04AtanRatio_exact q11EdgeS000G028082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P04AtanSeries.lo = N3.frac (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_869a4a9a8b37392c
  have hBridge5 : q11EdgeS000G028082P04AtanSeries.hi = N3.frac (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11690ca53a3b37f0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt8 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt9 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082P04AtanSeries.lo) = N3.frac (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082P04AtanSeries.hi) = N3.frac (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082P04AtanShifted.lo = N3.frac (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aba80fd6e7ab812c
  have hBridge17 : q11EdgeS000G028082P04AtanShifted.hi = N3.frac (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d88dcfd3992bddf6
  have hInt18 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082P04AtanSeries.lo) = q11EdgeS000G028082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082P04AtanSeries.hi) = q11EdgeS000G028082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_20b92f69e1ad0196 : q11EdgeS000G028082P04AtanPositive.lo = N3.frac (38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c472d9b76e9cf4cd : q11EdgeS000G028082P04AtanPositive.hi = N3.frac (38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P04AtanPositive_exact : atanP q11EdgeS000G028082P04AtanMagnitude = q11EdgeS000G028082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082P04AtanMagnitude q11EdgeS000G028082P04AtanReduced q11EdgeS000G028082P04AtanShifted q11EdgeS000G028082P04AtanPositive
    q11EdgeS000G028082P04AtanReduced_exact q11EdgeS000G028082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P04AtanMagnitude = N3.frac (8279848620820271116819) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (8279848620820271116819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8029520602770271116818 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082P04AtanShifted.lo = N3.frac (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aba80fd6e7ab812c
  have hBridge24 : q11EdgeS000G028082P04AtanShifted.hi = N3.frac (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d88dcfd3992bddf6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (7988095777703906464643891492656916418310610720133569568092711146274342139289787106462896608296787470015865793436940548790600168052768823157940798918935496477 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571 : Int) * 100000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P04AtanShifted.hi) = N3.frac (38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (7988095777463531825552580244871461035725185073850728242675876737271760474492843170358165114425828536853548716664082652681776709977689254323961978819003496675 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797 : Int) * 200000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P04AtanShifted.lo) = N3.frac (38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082P04AtanPositive.lo = N3.frac (38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20b92f69e1ad0196
  have hBridge46 : q11EdgeS000G028082P04AtanPositive.hi = N3.frac (38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c472d9b76e9cf4cd
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P04AtanShifted.hi) = q11EdgeS000G028082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P04AtanShifted.lo) = q11EdgeS000G028082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082P04AtanValue_exact : atanI q11EdgeS000G028082P04AtanArgument = q11EdgeS000G028082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082P04AtanArgument q11EdgeS000G028082P04AtanMagnitude q11EdgeS000G028082P04AtanPositive q11EdgeS000G028082P04AtanValue
    q11EdgeS000G028082P04AtanMagnitude_exact q11EdgeS000G028082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P04AtanArgument = N3.frac (8279848620820271116819) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (8279848620820271116819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279848620820271116819 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P04AtanPositive.lo = N3.frac (38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20b92f69e1ad0196
  have hBridge10 : q11EdgeS000G028082P04AtanPositive.hi = N3.frac (38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c472d9b76e9cf4cd
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1693876968476 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12405945062487381287350207658297373172803623416626657260611925736148850322029451223206955753283366470926746300759031735457665084874048330333346592669274899146262809826820096 rfl
  have hInt13 : (38830286383451992427241770262778776840311142057718244377576902404061369920254446786664721723100050922094761596714678029476150121442382462850162649675500359700348590285235571 : Int) * 1099511627776 < ((1693876968476 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12799162618312911111751353007275140299264520337904941618409417798191379910286542849394223957626095539135081167023180811313307790529269196177283069768920300853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS000G028082P04AtanPositive.lo) = N3.frac (1693876968476) 1099511627776 := root129_rdn_cert (1693876968476 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1693876968478 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12405945276234712055967261908278973985131383479309985350718721675923920200653547727011065878161336702282381360214949873652599176231362924842571023090737166716909856564969471 rfl
  have hInt17 : (38830286383474916339329476332473352889421501397442404526172826848668166943656220063184301472843990104681041447445591944914034738105165097013649588418126307055229924632582797 : Int) * 1099511627776 ≤ (1693876968478 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12799162404565580343134298757293539486936760275221613528302621858416310031662446345590113832748125307779446107567262673118373699171954601668058639347458033283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS000G028082P04AtanPositive.hi) = N3.frac (1693876968478) 1099511627776 := root129_rup_cert (1693876968478 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082P04AtanValue.lo = N3.frac (423469242119) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G028082P04AtanValue.hi = N3.frac (846938484239) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693876968476 : Int) * 274877906944 = (423469242119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082P04AtanPositive.lo) = q11EdgeS000G028082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693876968478 : Int) * 549755813888 = (846938484239 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082P04AtanPositive.hi) = q11EdgeS000G028082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082P04 : EV := ⟨⟨((-102154306655 : Rat) / 137438953472), ((-817234451985 : Rat) / 1099511627776)⟩, ⟨((1109111969053 : Rat) / 2199023255552), ((138638996321 : Rat) / 274877906944)⟩, ⟨((423469242119 : Rat) / 274877906944), ((846938484239 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G028082P04AtU_exact : edge q11EdgeS000G028082P04U q11EdgeS000G028082Y = q11EdgeS000G028082P04 := by
  refine q11Edge082_exact q11EdgeS000G028082P04U q11EdgeS000G028082Y q11EdgeS000G028082P04LogArgument q11EdgeS000G028082P04AtanArgument q11EdgeS000G028082P04LogValue q11EdgeS000G028082P04AtanValue q11EdgeS000G028082P04
    q11EdgeS000G028082P04LogArgument_exact q11EdgeS000G028082P04AtanArgument_exact q11EdgeS000G028082P04LogValue_exact q11EdgeS000G028082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P04U = N3.frac (8279848620820271116819) (5002389890224093405000) := rfl
  have hBridge5 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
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
  have hInt17 : 0 < (5002389890224093405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002389890224093404999 rfl
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (8279848620820271116819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279848620820271116819 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082P04LogValue.lo = N3.frac (1109111969053) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082P04LogValue.hi = N3.frac (138638996321) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109111969053 : Int) * (2199023255552 : Int) = (1109111969053 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.lo) = N3.frac (1109111969053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (138638996321 : Int) * (274877906944 : Int) = (138638996321 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.hi) = N3.frac (138638996321) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082P04AtanValue.lo = N3.frac (423469242119) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G028082P04AtanValue.hi = N3.frac (846938484239) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109111969053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089911286499 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089911286499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8279848620820271116819 : Int) * (-1089911286499 : Int) * (11000371701940997778290832834560000 : Int) = (-9024300462335192529590167806526681 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9024300462335192529590167806526681) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (423469242119 : Int) * (2148510098035351128572428288 : Int) = (165634712632476331637421875 : Int) * 1000477978044818681 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082P04AtanValue.lo) = N3.frac (165634712632476331637421875) (2148510098035351128572428288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9024300462335192529590167806526681 : Int) * 2148510098035351128572428288 + (165634712632476331637421875 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-8176250733656913711606567806526681 : Int) * 11000371701940997778290832834560000 * 2148510098035351128572428288 := rfl
  have hBridge57 : ((q11EdgeS000G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P04AtanValue.lo)) = N3.frac (-8176250733656913711606567806526681) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((138638996321 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136238910623 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.hi) - (1 : Rat)) = N3.frac (-136238910623) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375046462742624722286354104320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8279848620820271116819 : Int) * (-136238910623 : Int) * (1375046462742624722286354104320000 : Int) = (-1128037556223902733630932133068237 : Int) * 5002389890224093405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1128037556223902733630932133068237) (1375046462742624722286354104320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (846938484239 : Int) * (4297020196070702257144856576 : Int) = (331269425265343800803046875 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082P04AtanValue.hi) = N3.frac (331269425265343800803046875) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375046462742624722286354104320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375046462742624722286354104320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1128037556223902733630932133068237 : Int) * 4297020196070702257144856576 + (331269425265343800803046875 : Int) * 1375046462742624722286354104320000) * (1375046462742624722286354104320000 : Int) = (-1022031340138992717373957133068237 : Int) * 1375046462742624722286354104320000 * 4297020196070702257144856576 := rfl
  have hBridge77 : ((q11EdgeS000G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P04AtanValue.hi)) = N3.frac (-1022031340138992717373957133068237) (1375046462742624722286354104320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-817234453240 : Int) * 11000371701940997778290832834560000 ≤ (-8176250733656913711606567806526681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4692141916652320209212112889708544 rfl
  have hInt80 : (-8176250733656913711606567806526681 : Int) * 1099511627776 < ((-817234453240 : Int)+1) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6308229785288677569078719944851455 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P04AtanValue.lo))) = N3.frac (-817234453240) 1099511627776 := root129_rdn_cert (-817234453240 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375046462742624722286354104320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-817234451985 : Int)-1) * 1375046462742624722286354104320000 < (-1022031340138992717373957133068237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446072712094913919593574026969087 rfl
  have hInt84 : (-1022031340138992717373957133068237 : Int) * 1099511627776 ≤ (-817234451985 : Int) * 1375046462742624722286354104320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928973750647710802692780077350912 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P04AtanValue.hi))) = N3.frac (-817234451985) 1099511627776 := root129_rup_cert (-817234451985 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082P04.g.lo = N3.frac (-102154306655) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-817234453240 : Int) * 137438953472 = (-102154306655 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P04AtanValue.lo))) = q11EdgeS000G028082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082P04.g.hi = N3.frac (-817234451985) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-817234451985 : Int) * 1099511627776 = (-817234451985 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P04AtanValue.hi))) = q11EdgeS000G028082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082P04.l.lo = N3.frac (1109111969053) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109111969053 : Int) * 2199023255552 = (1109111969053 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.lo) = q11EdgeS000G028082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082P04.l.hi = N3.frac (138638996321) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (138638996321 : Int) * 274877906944 = (138638996321 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P04LogValue.hi) = q11EdgeS000G028082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082P04.a.lo = N3.frac (423469242119) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423469242119 : Int) * 274877906944 = (423469242119 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G028082P04AtanValue.lo = q11EdgeS000G028082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082P04.a.hi = N3.frac (846938484239) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846938484239 : Int) * 549755813888 = (846938484239 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G028082P04AtanValue.hi = q11EdgeS000G028082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082P04_exact : edge (q11EdgeS000G028082X - pinnedEdge 4) q11EdgeS000G028082Y = q11EdgeS000G028082P04 := by
  rw [q11EdgeS000G028082P04U_exact]
  exact q11EdgeS000G028082P04AtU_exact

end Li2Lean.P0.Q11Data
end
