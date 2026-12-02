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
def q11EdgeS000G028082E0U : Rat := ((12031641038488341170569 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082E0LogArgument : Rat := ((144823050195657649906766853520116701151783761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082E0AtanArgument : Rat := ((12031641038488341170569 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082E0U_exact : q11EdgeS000G028082X = q11EdgeS000G028082E0U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082E0U = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031641038488341170569 : Int) * 5002389890224093405000 = (12031641038488341170569 : Int) * 5002389890224093405000 := rfl
  have hBridge6 : q11EdgeS000G028082X = q11EdgeS000G028082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G028082E0LogArgument_exact : q11EdgeS000G028082E0U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082E0LogArgument := by
  have hBridge1 : q11EdgeS000G028082E0U = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031641038488341170569 : Int) * (12031641038488341170569 : Int) * (25023904613816217267225568754164494025000000 : Int) = (144760386079036808780964353520116701151783761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082E0U * q11EdgeS000G028082E0U) = N3.frac (144760386079036808780964353520116701151783761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0U ^ 2) = (q11EdgeS000G028082E0U * q11EdgeS000G028082E0U) := pow_two q11EdgeS000G028082E0U
  have hBridge8 : (q11EdgeS000G028082E0U ^ 2) = N3.frac (144760386079036808780964353520116701151783761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144760386079036808780964353520116701151783761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (144823050195657649906766853520116701151783761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082E0U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (144823050195657649906766853520116701151783761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082E0LogArgument = N3.frac (144823050195657649906766853520116701151783761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144823050195657649906766853520116701151783761 : Int) * 25023904613816217267225568754164494025000000 = (144823050195657649906766853520116701151783761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082E0U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082E0AtanArgument_exact : q11EdgeS000G028082E0U / q11EdgeS000G028082Y = q11EdgeS000G028082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G028082E0U = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031641038488341170569 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (12031641038488341170569 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082E0U / q11EdgeS000G028082Y) = N3.frac (12031641038488341170569) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082E0AtanArgument = N3.frac (12031641038488341170569) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031641038488341170569 : Int) * 250328018050000000000 = (12031641038488341170569 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082E0U / q11EdgeS000G028082Y) = q11EdgeS000G028082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082E0LogK : Int := 3
def q11EdgeS000G028082E0LogDown : Rat := ((795412577081 : Rat) / 1099511627776)
def q11EdgeS000G028082E0LogUp : Rat := ((397706288541 : Rat) / 549755813888)
def q11EdgeS000G028082E0LogY : Rat := ((-304099050695 : Rat) / 1894924204857)
theorem q11EdgeS000G028082E0LogK_exact : logRed q11EdgeS000G028082E0LogArgument = q11EdgeS000G028082E0LogK := by
  have hBridge1 : q11EdgeS000G028082E0LogArgument = N3.frac (144823050195657649906766853520116701151783761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11510794303827864499017126473436936161262159 : Int) * 144823050195657649906766853520116701151783761 + (66617435087838051333630567817648771398304480 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082E0LogArgument.num = (144823050195657649906766853520116701151783761 : Int) ∧ q11EdgeS000G028082E0LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (-11510794303827864499017126473436936161262159) (66617435087838051333630567817648771398304480) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144823050195657649906766853520116701151783761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144823050195657649906766853520116701151783761 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144823050195657649906766853520116701151783761 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100095618455264869068902275016657976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144823050195657649906766853520116701151783761 : Int) * 1 * (100095618455264869068902275016657976100000000 : Int) = (144823050195657649906766853520116701151783761 : Int) * 25023904613816217267225568754164494025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082E0LogArgument / pow2z (2 : Int)) = N3.frac (144823050195657649906766853520116701151783761) (100095618455264869068902275016657976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100095618455264869068902275016657976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100095618455264869068902275016657976099999999 rfl
  have hInt41 : (4 : Int) * 100095618455264869068902275016657976100000000 < (144823050195657649906766853520116701151783761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34086676765913473444691460493718199055351282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G028082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G028082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144823050195657649906766853520116701151783761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G028082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G028082E0LogDown_exact : rdn (q11EdgeS000G028082E0LogArgument / pow2z q11EdgeS000G028082E0LogK) = q11EdgeS000G028082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G028082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E0LogArgument = N3.frac (144823050195657649906766853520116701151783761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200191236910529738137804550033315952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144823050195657649906766853520116701151783761 : Int) * 1 * (200191236910529738137804550033315952200000000 : Int) = (144823050195657649906766853520116701151783761 : Int) * 25023904613816217267225568754164494025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E0LogArgument / pow2z q11EdgeS000G028082E0LogK) = N3.frac (144823050195657649906766853520116701151783761) (200191236910529738137804550033315952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200191236910529738137804550033315952200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795412577081 : Int) * 200191236910529738137804550033315952200000000 ≤ (144823050195657649906766853520116701151783761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75430298736750697737823697571685574873345536 rfl
  have hInt18 : (144823050195657649906766853520116701151783761 : Int) * 1099511627776 < ((795412577081 : Int)+1) * 200191236910529738137804550033315952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124760938173779040399980852461630377326654463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082E0LogArgument / pow2z q11EdgeS000G028082E0LogK)) = N3.frac (795412577081) 1099511627776 := root129_rdn_cert (795412577081 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082E0LogDown = N3.frac (795412577081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795412577081 : Int) * 1099511627776 = (795412577081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082E0LogArgument / pow2z q11EdgeS000G028082E0LogK)) = q11EdgeS000G028082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082E0LogUp_exact : rup (q11EdgeS000G028082E0LogArgument / pow2z q11EdgeS000G028082E0LogK) = q11EdgeS000G028082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G028082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E0LogArgument = N3.frac (144823050195657649906766853520116701151783761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200191236910529738137804550033315952200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144823050195657649906766853520116701151783761 : Int) * 1 * (200191236910529738137804550033315952200000000 : Int) = (144823050195657649906766853520116701151783761 : Int) * 25023904613816217267225568754164494025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E0LogArgument / pow2z q11EdgeS000G028082E0LogK) = N3.frac (144823050195657649906766853520116701151783761) (200191236910529738137804550033315952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200191236910529738137804550033315952200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795412577082 : Int)-1) * 200191236910529738137804550033315952200000000 < (144823050195657649906766853520116701151783761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75430298736750697737823697571685574873345535 rfl
  have hInt18 : (144823050195657649906766853520116701151783761 : Int) * 1099511627776 ≤ (795412577082 : Int) * 200191236910529738137804550033315952200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124760938173779040399980852461630377326654464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082E0LogArgument / pow2z q11EdgeS000G028082E0LogK)) = N3.frac (795412577082) 1099511627776 := root129_rup_cert (795412577082 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082E0LogUp = N3.frac (397706288541) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795412577082 : Int) * 549755813888 = (397706288541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082E0LogArgument / pow2z q11EdgeS000G028082E0LogK)) = q11EdgeS000G028082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082E0LogY_exact : logCoordinate q11EdgeS000G028082E0LogDown = q11EdgeS000G028082E0LogY := by
  have hBridge1 : q11EdgeS000G028082E0LogDown = N3.frac (795412577081) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795412577081 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304099050695 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082E0LogDown - (1 : Rat)) = N3.frac (-304099050695) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795412577081 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894924204857 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082E0LogDown + (1 : Rat)) = N3.frac (1894924204857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304099050695 : Int) * 1099511627776 * (1894924204857 : Int) = (-304099050695 : Int) * 1099511627776 * (1894924204857 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082E0LogDown - (1 : Rat)) / (q11EdgeS000G028082E0LogDown + (1 : Rat))) = N3.frac (-304099050695) (1894924204857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082E0LogDown = ((q11EdgeS000G028082E0LogDown - (1 : Rat)) / (q11EdgeS000G028082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082E0LogDown = N3.frac (-304099050695) (1894924204857) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt23 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304099050695 : Int) * 1894924204857 = (-304099050695 : Int) * 1894924204857 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082E0LogDown = q11EdgeS000G028082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082E0LogH0 : Rat := ((4214897701320806365261528220226418346864500938950433852735014790652087442749976737484430812059818029907066295678212515240468 : Rat) / 4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743)
def q11EdgeS000G028082E0LogH1 : Rat := ((393999047139605704924832583024847346738032344623053859337329919423366534957333243967701153892324109 : Rat) / 1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407)
def q11EdgeS000G028082E0LogH2 : Rat := ((330161262403632439878459156601774046289747509822875239378520135217154849568 : Rat) / 1620388320111502398178130306888438023873031998154784149138602602187939109715)
def q11EdgeS000G028082E0LogH3 : Rat := ((13157106876175996917409130331894423842544485788901 : Rat) / 90253782730450837388924252846054164983237924951207)
def q11EdgeS000G028082E0LogH4 : Rat := ((407377790478633054001436 : Rat) / 3590737742152933702390449)
def q11EdgeS000G028082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082E0LogP1 : Rat := ((92476232633600179983025 : Rat) / 3590737742152933702390449)
def q11EdgeS000G028082E0LogP2 : Rat := ((8551853602103738880153139998121673889288150625 : Rat) / 12893397532921548198417750406579166426176846421601)
def q11EdgeS000G028082E0LogP3 : Rat := ((790843203156637026229871588237096441698646018734601893596446143140625 : Rat) / 46296809146042925662232294482526800682086628518708118546817217205369688849)
def q11EdgeS000G028082E0LogP4 : Rat := ((73134200031814693835820914964349647712556581241674302268556883751606902635406092032687890625 : Rat) / 166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201)
def q11EdgeS000G028082E0LogP5 : Rat := ((6763175295614345311242687538176437492298222062124523710014006139165258905161680878380444069799719971565435556640625 : Rat) / 596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249)
def q11EdgeS000G028082E0LogP6 : Rat := ((625432971979049864088588480226382426685271642522902953307063040549449071172522936263787393791111035820045721565552182073576926738525390625 : Rat) / 2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801)
theorem q11EdgeS000G028082E0LogH6_exact : hsum (q11EdgeS000G028082E0LogY ^ 2) 6 0 = q11EdgeS000G028082E0LogH6 := by
  have hBridge1 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt2 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge6 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge8 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082E0LogH5_exact : hsum (q11EdgeS000G028082E0LogY ^ 2) 5 1 = q11EdgeS000G028082E0LogH5 := by
  have hBridge1 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt2 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge6 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge8 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92476232633600179983025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3590737742152933702390449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH6)) = q11EdgeS000G028082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 5 0 q11EdgeS000G028082E0LogH6 q11EdgeS000G028082E0LogH5 q11EdgeS000G028082E0LogH6_exact hBridge32
theorem q11EdgeS000G028082E0LogH4_exact : hsum (q11EdgeS000G028082E0LogY ^ 2) 4 2 = q11EdgeS000G028082E0LogH4 := by
  have hBridge1 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt2 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge6 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge8 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E0LogH4 = N3.frac (407377790478633054001436) (3590737742152933702390449) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92476232633600179983025 : Int) * (1 : Int) * (3590737742152933702390449 : Int) = (8406930239418198180275 : Int) * 3590737742152933702390449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH5) = N3.frac (8406930239418198180275) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3590737742152933702390449 + (8406930239418198180275 : Int) * 9) * (3590737742152933702390449 : Int) = (407377790478633054001436 : Int) * 9 * 3590737742152933702390449 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH5)) = N3.frac (407377790478633054001436) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (407377790478633054001436 : Int) * 3590737742152933702390449 = (407377790478633054001436 : Int) * 3590737742152933702390449 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH5)) = q11EdgeS000G028082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 4 1 q11EdgeS000G028082E0LogH5 q11EdgeS000G028082E0LogH4 q11EdgeS000G028082E0LogH5_exact hBridge32
theorem q11EdgeS000G028082E0LogH3_exact : hsum (q11EdgeS000G028082E0LogY ^ 2) 3 3 = q11EdgeS000G028082E0LogH3 := by
  have hBridge1 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt2 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge6 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge8 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E0LogH3 = N3.frac (13157106876175996917409130331894423842544485788901) (90253782730450837388924252846054164983237924951207) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E0LogH4 = N3.frac (407377790478633054001436) (3590737742152933702390449) := rfl
  have hInt19 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12893397532921548198417750406579166426176846421601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92476232633600179983025 : Int) * (407377790478633054001436 : Int) * (12893397532921548198417750406579166426176846421601 : Int) = (37672763322064102713054275045036773766805623900 : Int) * 3590737742152933702390449 * 3590737742152933702390449 := rfl
  have hBridge23 : ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH4) = N3.frac (37672763322064102713054275045036773766805623900) (12893397532921548198417750406579166426176846421601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12893397532921548198417750406579166426176846421601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90253782730450837388924252846054164983237924951207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12893397532921548198417750406579166426176846421601 + (37672763322064102713054275045036773766805623900 : Int) * 7) * (90253782730450837388924252846054164983237924951207 : Int) = (13157106876175996917409130331894423842544485788901 : Int) * 7 * 12893397532921548198417750406579166426176846421601 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH4)) = N3.frac (13157106876175996917409130331894423842544485788901) (90253782730450837388924252846054164983237924951207) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90253782730450837388924252846054164983237924951207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90253782730450837388924252846054164983237924951207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13157106876175996917409130331894423842544485788901 : Int) * 90253782730450837388924252846054164983237924951207 = (13157106876175996917409130331894423842544485788901 : Int) * 90253782730450837388924252846054164983237924951207 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH4)) = q11EdgeS000G028082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 3 2 q11EdgeS000G028082E0LogH4 q11EdgeS000G028082E0LogH3 q11EdgeS000G028082E0LogH4_exact hBridge32
theorem q11EdgeS000G028082E0LogH2_exact : hsum (q11EdgeS000G028082E0LogY ^ 2) 2 4 = q11EdgeS000G028082E0LogH2 := by
  have hBridge1 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt2 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge6 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge8 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E0LogH2 = N3.frac (330161262403632439878459156601774046289747509822875239378520135217154849568) (1620388320111502398178130306888438023873031998154784149138602602187939109715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E0LogH3 = N3.frac (13157106876175996917409130331894423842544485788901) (90253782730450837388924252846054164983237924951207) := rfl
  have hInt19 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90253782730450837388924252846054164983237924951207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324077664022300479635626061377687604774606399630956829827720520437587821943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92476232633600179983025 : Int) * (13157106876175996917409130331894423842544485788901 : Int) * (324077664022300479635626061377687604774606399630956829827720520437587821943 : Int) = (1216719676266392048566619044817288303028222038383681910159922955913405525 : Int) * 3590737742152933702390449 * 90253782730450837388924252846054164983237924951207 := rfl
  have hBridge23 : ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH3) = N3.frac (1216719676266392048566619044817288303028222038383681910159922955913405525) (324077664022300479635626061377687604774606399630956829827720520437587821943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324077664022300479635626061377687604774606399630956829827720520437587821943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1620388320111502398178130306888438023873031998154784149138602602187939109715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324077664022300479635626061377687604774606399630956829827720520437587821943 + (1216719676266392048566619044817288303028222038383681910159922955913405525 : Int) * 5) * (1620388320111502398178130306888438023873031998154784149138602602187939109715 : Int) = (330161262403632439878459156601774046289747509822875239378520135217154849568 : Int) * 5 * 324077664022300479635626061377687604774606399630956829827720520437587821943 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH3)) = N3.frac (330161262403632439878459156601774046289747509822875239378520135217154849568) (1620388320111502398178130306888438023873031998154784149138602602187939109715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1620388320111502398178130306888438023873031998154784149138602602187939109715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1620388320111502398178130306888438023873031998154784149138602602187939109715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (330161262403632439878459156601774046289747509822875239378520135217154849568 : Int) * 1620388320111502398178130306888438023873031998154784149138602602187939109715 = (330161262403632439878459156601774046289747509822875239378520135217154849568 : Int) * 1620388320111502398178130306888438023873031998154784149138602602187939109715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH3)) = q11EdgeS000G028082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 2 3 q11EdgeS000G028082E0LogH3 q11EdgeS000G028082E0LogH2 q11EdgeS000G028082E0LogH3_exact hBridge32
theorem q11EdgeS000G028082E0LogH1_exact : hsum (q11EdgeS000G028082E0LogY ^ 2) 1 5 = q11EdgeS000G028082E0LogH1 := by
  have hBridge1 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt2 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge6 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge8 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E0LogH1 = N3.frac (393999047139605704924832583024847346738032344623053859337329919423366534957333243967701153892324109) (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E0LogH2 = N3.frac (330161262403632439878459156601774046289747509822875239378520135217154849568) (1620388320111502398178130306888438023873031998154784149138602602187939109715) := rfl
  have hInt19 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1620388320111502398178130306888438023873031998154784149138602602187939109715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92476232633600179983025 : Int) * (330161262403632439878459156601774046289747509822875239378520135217154849568 : Int) * (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 : Int) = (6106413941728285287058139979991845478972961960999945897276123929908624173467748050969303733716640 : Int) * 3590737742152933702390449 * 1620388320111502398178130306888438023873031998154784149138602602187939109715 := rfl
  have hBridge23 : ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH2) = N3.frac (6106413941728285287058139979991845478972961960999945897276123929908624173467748050969303733716640) (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 + (6106413941728285287058139979991845478972961960999945897276123929908624173467748050969303733716640 : Int) * 3) * (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 : Int) = (393999047139605704924832583024847346738032344623053859337329919423366534957333243967701153892324109 : Int) * 3 * 1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH2)) = N3.frac (393999047139605704924832583024847346738032344623053859337329919423366534957333243967701153892324109) (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (393999047139605704924832583024847346738032344623053859337329919423366534957333243967701153892324109 : Int) * 1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 = (393999047139605704924832583024847346738032344623053859337329919423366534957333243967701153892324109 : Int) * 1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH2)) = q11EdgeS000G028082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 1 4 q11EdgeS000G028082E0LogH2 q11EdgeS000G028082E0LogH1 q11EdgeS000G028082E0LogH2_exact hBridge32
theorem q11EdgeS000G028082E0LogH0_exact : hsum (q11EdgeS000G028082E0LogY ^ 2) 0 6 = q11EdgeS000G028082E0LogH0 := by
  have hBridge1 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt2 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge6 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge8 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E0LogH0 = N3.frac (4214897701320806365261528220226418346864500938950433852735014790652087442749976737484430812059818029907066295678212515240468) (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E0LogH1 = N3.frac (393999047139605704924832583024847346738032344623053859337329919423366534957333243967701153892324109) (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407) := rfl
  have hInt19 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92476232633600179983025 : Int) * (393999047139605704924832583024847346738032344623053859337329919423366534957333243967701153892324109 : Int) * (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 : Int) = (36435547540698980737946886453171049234839912593758403932685146264987128311529816543200721181032900799109816993417418249725 : Int) * 3590737742152933702390449 * 1163677899593632258913323329134566503777178147986161740320161386480373732351596487750195550475822407 := rfl
  have hBridge23 : ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH1) = N3.frac (36435547540698980737946886453171049234839912593758403932685146264987128311529816543200721181032900799109816993417418249725) (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 + (36435547540698980737946886453171049234839912593758403932685146264987128311529816543200721181032900799109816993417418249725 : Int) * 1) * (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 : Int) = (4214897701320806365261528220226418346864500938950433852735014790652087442749976737484430812059818029907066295678212515240468 : Int) * 1 * 4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH1)) = N3.frac (4214897701320806365261528220226418346864500938950433852735014790652087442749976737484430812059818029907066295678212515240468) (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4214897701320806365261528220226418346864500938950433852735014790652087442749976737484430812059818029907066295678212515240468 : Int) * 4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 = (4214897701320806365261528220226418346864500938950433852735014790652087442749976737484430812059818029907066295678212515240468 : Int) * 4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082E0LogY ^ 2) * q11EdgeS000G028082E0LogH1)) = q11EdgeS000G028082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 0 5 q11EdgeS000G028082E0LogH1 q11EdgeS000G028082E0LogH0 q11EdgeS000G028082E0LogH1_exact hBridge32
theorem q11EdgeS000G028082E0LogP0_exact : (q11EdgeS000G028082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082E0LogP0 := by
  have hBridge1 : q11EdgeS000G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082E0LogP1_exact : (q11EdgeS000G028082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082E0LogP1 := by
  have hBridge1 : q11EdgeS000G028082E0LogP1 = N3.frac (92476232633600179983025) (3590737742152933702390449) := rfl
  have hBridge2 : q11EdgeS000G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt4 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge8 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge10 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92476232633600179983025 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1 * 3590737742152933702390449 := rfl
  have hBridge15 : (q11EdgeS000G028082E0LogP0 * (q11EdgeS000G028082E0LogY ^ 2)) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92476232633600179983025 : Int) * 3590737742152933702390449 = (92476232633600179983025 : Int) * 3590737742152933702390449 := rfl
  have hBridge19 : (q11EdgeS000G028082E0LogP0 * (q11EdgeS000G028082E0LogY ^ 2)) = q11EdgeS000G028082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 0 q11EdgeS000G028082E0LogP0 q11EdgeS000G028082E0LogP1 q11EdgeS000G028082E0LogP0_exact hBridge19
theorem q11EdgeS000G028082E0LogP2_exact : (q11EdgeS000G028082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082E0LogP2 := by
  have hBridge1 : q11EdgeS000G028082E0LogP2 = N3.frac (8551853602103738880153139998121673889288150625) (12893397532921548198417750406579166426176846421601) := rfl
  have hBridge2 : q11EdgeS000G028082E0LogP1 = N3.frac (92476232633600179983025) (3590737742152933702390449) := rfl
  have hBridge3 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt4 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge8 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge10 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge9.trans hBridge8
  have hInt11 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12893397532921548198417750406579166426176846421601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92476232633600179983025 : Int) * (92476232633600179983025 : Int) * (12893397532921548198417750406579166426176846421601 : Int) = (8551853602103738880153139998121673889288150625 : Int) * 3590737742152933702390449 * 3590737742152933702390449 := rfl
  have hBridge15 : (q11EdgeS000G028082E0LogP1 * (q11EdgeS000G028082E0LogY ^ 2)) = N3.frac (8551853602103738880153139998121673889288150625) (12893397532921548198417750406579166426176846421601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12893397532921548198417750406579166426176846421601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12893397532921548198417750406579166426176846421601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8551853602103738880153139998121673889288150625 : Int) * 12893397532921548198417750406579166426176846421601 = (8551853602103738880153139998121673889288150625 : Int) * 12893397532921548198417750406579166426176846421601 := rfl
  have hBridge19 : (q11EdgeS000G028082E0LogP1 * (q11EdgeS000G028082E0LogY ^ 2)) = q11EdgeS000G028082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 1 q11EdgeS000G028082E0LogP1 q11EdgeS000G028082E0LogP2 q11EdgeS000G028082E0LogP1_exact hBridge19
theorem q11EdgeS000G028082E0LogP3_exact : (q11EdgeS000G028082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082E0LogP3 := by
  have hBridge1 : q11EdgeS000G028082E0LogP3 = N3.frac (790843203156637026229871588237096441698646018734601893596446143140625) (46296809146042925662232294482526800682086628518708118546817217205369688849) := rfl
  have hBridge2 : q11EdgeS000G028082E0LogP2 = N3.frac (8551853602103738880153139998121673889288150625) (12893397532921548198417750406579166426176846421601) := rfl
  have hBridge3 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt4 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge8 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge10 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge9.trans hBridge8
  have hInt11 : (12893397532921548198417750406579166426176846421601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46296809146042925662232294482526800682086628518708118546817217205369688849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8551853602103738880153139998121673889288150625 : Int) * (92476232633600179983025 : Int) * (46296809146042925662232294482526800682086628518708118546817217205369688849 : Int) = (790843203156637026229871588237096441698646018734601893596446143140625 : Int) * 12893397532921548198417750406579166426176846421601 * 3590737742152933702390449 := rfl
  have hBridge15 : (q11EdgeS000G028082E0LogP2 * (q11EdgeS000G028082E0LogY ^ 2)) = N3.frac (790843203156637026229871588237096441698646018734601893596446143140625) (46296809146042925662232294482526800682086628518708118546817217205369688849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46296809146042925662232294482526800682086628518708118546817217205369688849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46296809146042925662232294482526800682086628518708118546817217205369688849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (790843203156637026229871588237096441698646018734601893596446143140625 : Int) * 46296809146042925662232294482526800682086628518708118546817217205369688849 = (790843203156637026229871588237096441698646018734601893596446143140625 : Int) * 46296809146042925662232294482526800682086628518708118546817217205369688849 := rfl
  have hBridge19 : (q11EdgeS000G028082E0LogP2 * (q11EdgeS000G028082E0LogY ^ 2)) = q11EdgeS000G028082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 2 q11EdgeS000G028082E0LogP2 q11EdgeS000G028082E0LogP3 q11EdgeS000G028082E0LogP2_exact hBridge19
theorem q11EdgeS000G028082E0LogP4_exact : (q11EdgeS000G028082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082E0LogP4 := by
  have hBridge1 : q11EdgeS000G028082E0LogP4 = N3.frac (73134200031814693835820914964349647712556581241674302268556883751606902635406092032687890625) (166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201) := rfl
  have hBridge2 : q11EdgeS000G028082E0LogP3 = N3.frac (790843203156637026229871588237096441698646018734601893596446143140625) (46296809146042925662232294482526800682086628518708118546817217205369688849) := rfl
  have hBridge3 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt4 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge8 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge10 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge9.trans hBridge8
  have hInt11 : (46296809146042925662232294482526800682086628518708118546817217205369688849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (790843203156637026229871588237096441698646018734601893596446143140625 : Int) * (92476232633600179983025 : Int) * (166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201 : Int) = (73134200031814693835820914964349647712556581241674302268556883751606902635406092032687890625 : Int) * 46296809146042925662232294482526800682086628518708118546817217205369688849 * 3590737742152933702390449 := rfl
  have hBridge15 : (q11EdgeS000G028082E0LogP3 * (q11EdgeS000G028082E0LogY ^ 2)) = N3.frac (73134200031814693835820914964349647712556581241674302268556883751606902635406092032687890625) (166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73134200031814693835820914964349647712556581241674302268556883751606902635406092032687890625 : Int) * 166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201 = (73134200031814693835820914964349647712556581241674302268556883751606902635406092032687890625 : Int) * 166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201 := rfl
  have hBridge19 : (q11EdgeS000G028082E0LogP3 * (q11EdgeS000G028082E0LogY ^ 2)) = q11EdgeS000G028082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 3 q11EdgeS000G028082E0LogP3 q11EdgeS000G028082E0LogP4 q11EdgeS000G028082E0LogP3_exact hBridge19
theorem q11EdgeS000G028082E0LogP5_exact : (q11EdgeS000G028082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082E0LogP5 := by
  have hBridge1 : q11EdgeS000G028082E0LogP5 = N3.frac (6763175295614345311242687538176437492298222062124523710014006139165258905161680878380444069799719971565435556640625) (596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249) := rfl
  have hBridge2 : q11EdgeS000G028082E0LogP4 = N3.frac (73134200031814693835820914964349647712556581241674302268556883751606902635406092032687890625) (166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201) := rfl
  have hBridge3 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt4 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge8 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge10 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge9.trans hBridge8
  have hInt11 : (166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73134200031814693835820914964349647712556581241674302268556883751606902635406092032687890625 : Int) * (92476232633600179983025 : Int) * (596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249 : Int) = (6763175295614345311242687538176437492298222062124523710014006139165258905161680878380444069799719971565435556640625 : Int) * 166239699941947465559046189876366643396739735426594534331451626640053390335942355392885078639403201 * 3590737742152933702390449 := rfl
  have hBridge15 : (q11EdgeS000G028082E0LogP4 * (q11EdgeS000G028082E0LogY ^ 2)) = N3.frac (6763175295614345311242687538176437492298222062124523710014006139165258905161680878380444069799719971565435556640625) (596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6763175295614345311242687538176437492298222062124523710014006139165258905161680878380444069799719971565435556640625 : Int) * 596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249 = (6763175295614345311242687538176437492298222062124523710014006139165258905161680878380444069799719971565435556640625 : Int) * 596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249 := rfl
  have hBridge19 : (q11EdgeS000G028082E0LogP4 * (q11EdgeS000G028082E0LogY ^ 2)) = q11EdgeS000G028082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 4 q11EdgeS000G028082E0LogP4 q11EdgeS000G028082E0LogP5 q11EdgeS000G028082E0LogP4_exact hBridge19
theorem q11EdgeS000G028082E0LogP6_exact : (q11EdgeS000G028082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082E0LogP6 := by
  have hBridge1 : q11EdgeS000G028082E0LogP6 = N3.frac (625432971979049864088588480226382426685271642522902953307063040549449071172522936263787393791111035820045721565552182073576926738525390625) (2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801) := rfl
  have hBridge2 : q11EdgeS000G028082E0LogP5 = N3.frac (6763175295614345311242687538176437492298222062124523710014006139165258905161680878380444069799719971565435556640625) (596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249) := rfl
  have hBridge3 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hInt4 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge8 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge10 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge9.trans hBridge8
  have hInt11 : (596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6763175295614345311242687538176437492298222062124523710014006139165258905161680878380444069799719971565435556640625 : Int) * (92476232633600179983025 : Int) * (2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801 : Int) = (625432971979049864088588480226382426685271642522902953307063040549449071172522936263787393791111035820045721565552182073576926738525390625 : Int) * 596923164825729626360511619110463899661380146622382206971761377769585759205492417277318584411255018443993782669256442427249 * 3590737742152933702390449 := rfl
  have hBridge15 : (q11EdgeS000G028082E0LogP5 * (q11EdgeS000G028082E0LogY ^ 2)) = N3.frac (625432971979049864088588480226382426685271642522902953307063040549449071172522936263787393791111035820045721565552182073576926738525390625) (2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (625432971979049864088588480226382426685271642522902953307063040549449071172522936263787393791111035820045721565552182073576926738525390625 : Int) * 2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801 = (625432971979049864088588480226382426685271642522902953307063040549449071172522936263787393791111035820045721565552182073576926738525390625 : Int) * 2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801 := rfl
  have hBridge19 : (q11EdgeS000G028082E0LogP5 * (q11EdgeS000G028082E0LogY ^ 2)) = q11EdgeS000G028082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0LogY ^ 2) 5 q11EdgeS000G028082E0LogP5 q11EdgeS000G028082E0LogP6 q11EdgeS000G028082E0LogP5_exact hBridge19
def q11EdgeS000G028082E0LogPositive : QI := ⟨((965195892641 : Rat) / 549755813888), ((1930391785495 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082E0LogPositive_exact : logPos q11EdgeS000G028082E0LogArgument q11EdgeS000G028082E0LogK = q11EdgeS000G028082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082E0LogArgument q11EdgeS000G028082E0LogK q11EdgeS000G028082E0LogDown q11EdgeS000G028082E0LogUp q11EdgeS000G028082E0LogY q11EdgeS000G028082E0LogH0 q11EdgeS000G028082E0LogP6 q11EdgeS000G028082E0LogPositive
    q11EdgeS000G028082E0LogDown_exact q11EdgeS000G028082E0LogUp_exact q11EdgeS000G028082E0LogY_exact q11EdgeS000G028082E0LogH0_exact q11EdgeS000G028082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E0LogDown = N3.frac (795412577081) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082E0LogUp = N3.frac (397706288541) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082E0LogY = N3.frac (-304099050695) (1894924204857) := rfl
  have hBridge7 : q11EdgeS000G028082E0LogH0 = N3.frac (4214897701320806365261528220226418346864500938950433852735014790652087442749976737484430812059818029907066295678212515240468) (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743) := rfl
  have hBridge8 : q11EdgeS000G028082E0LogP6 = N3.frac (625432971979049864088588480226382426685271642522902953307063040549449071172522936263787393791111035820045721565552182073576926738525390625) (2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795412577081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795412577080 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894924204857 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894924204856 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304099050695 : Int) * 1 < (0 : Int) * 1894924204857 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304099050694 rfl
  have hBridge16 : q11EdgeS000G028082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082E0LogY) = N3.frac (304099050695) (1894924204857) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304099050695) (1894924204857))
  have hInt18 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304099050695 : Int) * (4214897701320806365261528220226418346864500938950433852735014790652087442749976737484430812059818029907066295678212515240468 : Int) * (7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 : Int) = (-1281746389748194863327944157175806717241425965329763084275109427224083951360398086102348632289798620449183979588174607079094538447525260 : Int) * 1894924204857 * 4178462153780107384523581333773247297629661026356675448802329644387100314438446920941230090878785129107956478684795096990743 := rfl
  have hBridge22 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0) = N3.frac (-1281746389748194863327944157175806717241425965329763084275109427224083951360398086102348632289798620449183979588174607079094538447525260) (7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1281746389748194863327944157175806717241425965329763084275109427224083951360398086102348632289798620449183979588174607079094538447525260 : Int) * (7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 : Int) = (-2563492779496389726655888314351613434482851930659526168550218854448167902720796172204697264579597240898367959176349214158189076895050520 : Int) * 1 * 7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) = N3.frac (-2563492779496389726655888314351613434482851930659526168550218854448167902720796172204697264579597240898367959176349214158189076895050520) (7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4061570188918764473099471009057915190463435532267587768164516763734581350694458925644991070448787867565581719000663299019782786256579542008720775749738091098457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304099050695 : Int) * (625432971979049864088588480226382426685271642522902953307063040549449071172522936263787393791111035820045721565552182073576926738525390625 : Int) * (4061570188918764473099471009057915190463435532267587768164516763734581350694458925644991070448787867565581719000663299019782786256579542008720775749738091098457 : Int) = (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375 : Int) * 1894924204857 * 2143394537105123891699670238562902327050031304569114543933909031214855552577726067763014245806680644894679073045352970445204831308935563935074944801 := rfl
  have hBridge32 : ((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) = N3.frac (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375) (4061570188918764473099471009057915190463435532267587768164516763734581350694458925644991070448787867565581719000663299019782786256579542008720775749738091098457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894924204857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304099050695 : Int) * (-304099050695 : Int) * (3590737742152933702390449 : Int) = (92476232633600179983025 : Int) * 1894924204857 * 1894924204857 := rfl
  have hBridge37 : (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) = N3.frac (92476232633600179983025) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082E0LogY ^ 2) = (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogY) := pow_two q11EdgeS000G028082E0LogY
  have hBridge39 : (q11EdgeS000G028082E0LogY ^ 2) = N3.frac (92476232633600179983025) (3590737742152933702390449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3590737742152933702390449 - (92476232633600179983025 : Int) * 1) * (3590737742152933702390449 : Int) = (3498261509519333522407424 : Int) * 1 * 3590737742152933702390449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2)) = N3.frac (3498261509519333522407424) (3590737742152933702390449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4061570188918764473099471009057915190463435532267587768164516763734581350694458925644991070448787867565581719000663299019782786256579542008720775749738091098457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3590737742152933702390449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3956968088565162567300518113065993098070848577486222532655219383158120932190712056939331913933995230076313255267746479844279867720365846424472729845681600069632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3498261509519333522407424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375 : Int) * 3590737742152933702390449 * (3956968088565162567300518113065993098070848577486222532655219383158120932190712056939331913933995230076313255267746479844279867720365846424472729845681600069632 : Int) = (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375 : Int) * 4061570188918764473099471009057915190463435532267587768164516763734581350694458925644991070448787867565581719000663299019782786256579542008720775749738091098457 * (3498261509519333522407424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))) = N3.frac (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375) (3956968088565162567300518113065993098070848577486222532655219383158120932190712056939331913933995230076313255267746479844279867720365846424472729845681600069632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3956968088565162567300518113065993098070848577486222532655219383158120932190712056939331913933995230076313255267746479844279867720365846424472729845681600069632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1978484044282581283650259056532996549035424288743111266327609691579060466095356028469665956966997615038156627633873239922139933860182923212236364922840800034816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375 : Int) * (1978484044282581283650259056532996549035424288743111266327609691579060466095356028469665956966997615038156627633873239922139933860182923212236364922840800034816 : Int) = (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375 : Int) * 1 * 3956968088565162567300518113065993098070848577486222532655219383158120932190712056939331913933995230076313255267746479844279867720365846424472729845681600069632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2)))) = N3.frac (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375) (1978484044282581283650259056532996549035424288743111266327609691579060466095356028469665956966997615038156627633873239922139933860182923212236364922840800034816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G028082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G028082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G028082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397706288541 : Int) * 1099511627776 - (795412577081 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G028082E0LogUp - q11EdgeS000G028082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795412577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795412577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795412577081 : Int) = (1 : Int) * 1099511627776 * (795412577081 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082E0LogUp - q11EdgeS000G028082E0LogDown) / q11EdgeS000G028082E0LogDown) = N3.frac (1) (795412577081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1978484044282581283650259056532996549035424288743111266327609691579060466095356028469665956966997615038156627633873239922139933860182923212236364922840800034816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13849388309978068985551813395730975843247970021201778864293267841053423262667492199287661698768983305267096393437112679454979537021280462485654554459885600243712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2563492779496389726655888314351613434482851930659526168550218854448167902720796172204697264579597240898367959176349214158189076895050520 : Int) * 1978484044282581283650259056532996549035424288743111266327609691579060466095356028469665956966997615038156627633873239922139933860182923212236364922840800034816 - (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375 : Int) * 7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751) * (13849388309978068985551813395730975843247970021201778864293267841053423262667492199287661698768983305267096393437112679454979537021280462485654554459885600243712 : Int) = (-4483884061552831171397862855442608906646774433278873230856992242775766865739351472731827472416370000690082959498906064256451458842606764150415995104726120670865 : Int) * 7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 * 1978484044282581283650259056532996549035424288743111266327609691579060466095356028469665956966997615038156627633873239922139933860182923212236364922840800034816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))))) = N3.frac (-4483884061552831171397862855442608906646774433278873230856992242775766865739351472731827472416370000690082959498906064256451458842606764150415995104726120670865) (13849388309978068985551813395730975843247970021201778864293267841053423262667492199287661698768983305267096393437112679454979537021280462485654554459885600243712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13849388309978068985551813395730975843247970021201778864293267841053423262667492199287661698768983305267096393437112679454979537021280462485654554459885600243712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6603902964581522457862765024056899949668869982338799888750680847670280104955431079524832581886760380395458409040981616713990944395675879710032727460806656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4483884061552831171397862855442608906646774433278873230856992242775766865739351472731827472416370000690082959498906064256451458842606764150415995104726120670865 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 13849388309978068985551813395730975843247970021201778864293267841053423262667492199287661698768983305267096393437112679454979537021280462485654554459885600243712) * (6603902964581522457862765024056899949668869982338799888750680847670280104955431079524832581886760380395458409040981616713990944395675879710032727460806656000000000000000000000 : Int) = (11594347628150301949283979121096508641058761194133423639671975134529758915290788176640099728786235532079540582089082902250225082671618013796338379273201161091895873940059785531 : Int) * 13849388309978068985551813395730975843247970021201778864293267841053423262667492199287661698768983305267096393437112679454979537021280462485654554459885600243712 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))))) + ((q11EdgeS000G028082E0LogK : Rat) * L2.lo)) = N3.frac (11594347628150301949283979121096508641058761194133423639671975134529758915290788176640099728786235532079540582089082902250225082671618013796338379273201161091895873940059785531) (6603902964581522457862765024056899949668869982338799888750680847670280104955431079524832581886760380395458409040981616713990944395675879710032727460806656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1978484044282581283650259056532996549035424288743111266327609691579060466095356028469665956966997615038156627633873239922139933860182923212236364922840800034816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2563492779496389726655888314351613434482851930659526168550218854448167902720796172204697264579597240898367959176349214158189076895050520 : Int) * 1978484044282581283650259056532996549035424288743111266327609691579060466095356028469665956966997615038156627633873239922139933860182923212236364922840800034816 + (190193573052181599097408528219355674649021542029418182896289781469607753748813715485931736557185003122214044779580707782060540064241133773216552734375 : Int) * 7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751) * (4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904 : Int) = (-1494628019630040382889106822692963170525264996064190547481712560742569975054947640082811818537775229629830971929303145780773849964586401083680040759898127463205 : Int) * 7917869074276837642442421306666238154999709441227365744495768114359425636445168708134560371985963759145050516083947018301155872764638751 * 1978484044282581283650259056532996549035424288743111266327609691579060466095356028469665956966997615038156627633873239922139933860182923212236364922840800034816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))))) = N3.frac (-1494628019630040382889106822692963170525264996064190547481712560742569975054947640082811818537775229629830971929303145780773849964586401083680040759898127463205) (4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795412577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1494628019630040382889106822692963170525264996064190547481712560742569975054947640082811818537775229629830971929303145780773849964586401083680040759898127463205 : Int) * 795412577081 + (1 : Int) * 4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904) * (4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904 : Int) = (-1494628019624236523479523238688766145915100075801693074468025269867205278980439126615440983713473916611801351207542000114751710327816237379782874160935049098021 : Int) * 4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904 * 795412577081 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))))) + ((q11EdgeS000G028082E0LogUp - q11EdgeS000G028082E0LogDown) / q11EdgeS000G028082E0LogDown)) = N3.frac (-1494628019624236523479523238688766145915100075801693074468025269867205278980439126615440983713473916611801351207542000114751710327816237379782874160935049098021) (4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2201300988193840819287588341352299983222956660779599962916893615890093368318477026508277527295586793465152803013660538904663648131891959903344242486935552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1494628019624236523479523238688766145915100075801693074468025269867205278980439126615440983713473916611801351207542000114751710327816237379782874160935049098021 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904) * (2201300988193840819287588341352299983222956660779599962916893615890093368318477026508277527295586793465152803013660538904663648131891959903344242486935552000000000000000000000 : Int) = (3864782543142761172381343314818069134628262965180124376260125214348969353693456793248781079846614542964969409590064907145160301465100995845548460642900018080147199549440370583 : Int) * 4616462769992689661850604465243658614415990007067259621431089280351141087555830733095887232922994435089032131145704226484993179007093487495218184819961866747904 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))))) + ((q11EdgeS000G028082E0LogUp - q11EdgeS000G028082E0LogDown) / q11EdgeS000G028082E0LogDown)) + ((q11EdgeS000G028082E0LogK : Rat) * L2.hi)) = N3.frac (3864782543142761172381343314818069134628262965180124376260125214348969353693456793248781079846614542964969409590064907145160301465100995845548460642900018080147199549440370583) (2201300988193840819287588341352299983222956660779599962916893615890093368318477026508277527295586793465152803013660538904663648131891959903344242486935552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6603902964581522457862765024056899949668869982338799888750680847670280104955431079524832581886760380395458409040981616713990944395675879710032727460806656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930391785282 : Int) * 6603902964581522457862765024056899949668869982338799888750680847670280104955431079524832581886760380395458409040981616713990944395675879710032727460806656000000000000000000000 ≤ (11594347628150301949283979121096508641058761194133423639671975134529758915290788176640099728786235532079540582089082902250225082671618013796338379273201161091895873940059785531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725704779854088173153265729222358681166440760762080728574706966301667829720987312185127949170740325618179901891644371504939190420079493464761086775192885733233443947262509056 rfl
  have hInt115 : (11594347628150301949283979121096508641058761194133423639671975134529758915290788176640099728786235532079540582089082902250225082671618013796338379273201161091895873940059785531 : Int) * 1099511627776 < ((1930391785282 : Int)+1) * 6603902964581522457862765024056899949668869982338799888750680847670280104955431079524832581886760380395458409040981616713990944395675879710032727460806656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5878198184727434284709499294834541268502429221576719160175973881368612275234443767339704632716020054777278507149337245209051753975596386245271640685613770266766556052737490943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))))) + ((q11EdgeS000G028082E0LogK : Rat) * L2.lo))) = N3.frac (1930391785282) 1099511627776 := root129_rdn_cert (1930391785282 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2201300988193840819287588341352299983222956660779599962916893615890093368318477026508277527295586793465152803013660538904663648131891959903344242486935552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930391785495 : Int)-1) * 2201300988193840819287588341352299983222956660779599962916893615890093368318477026508277527295586793465152803013660538904663648131891959903344242486935552000000000000000000000 < (3864782543142761172381343314818069134628262965180124376260125214348969353693456793248781079846614542964969409590064907145160301465100995845548460642900018080147199549440370583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951290078033470952786496415155548408462907557708510116289058852757916833158548143419073194605274205338899163685585423509395516257853528885655142735995118293075649562996113407 rfl
  have hInt119 : (3864782543142761172381343314818069134628262965180124376260125214348969353693456793248781079846614542964969409590064907145160301465100995845548460642900018080147199549440370583 : Int) * 1099511627776 ≤ (1930391785495 : Int) * 2201300988193840819287588341352299983222956660779599962916893615890093368318477026508277527295586793465152803013660538904663648131891959903344242486935552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250010910160369866501091926196751574760049103071089846627834763132176535159928883089204332690312588126253639328075115395268131874038431017689099750940433706924350437003886592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))))) + ((q11EdgeS000G028082E0LogUp - q11EdgeS000G028082E0LogDown) / q11EdgeS000G028082E0LogDown)) + ((q11EdgeS000G028082E0LogK : Rat) * L2.hi))) = N3.frac (1930391785495) 1099511627776 := root129_rup_cert (1930391785495 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082E0LogPositive.lo = N3.frac (965195892641) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G028082E0LogPositive.hi = N3.frac (1930391785495) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930391785282 : Int) * 549755813888 = (965195892641 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))))) + ((q11EdgeS000G028082E0LogK : Rat) * L2.lo))) = q11EdgeS000G028082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930391785495 : Int) * 1099511627776 = (1930391785495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082E0LogY * q11EdgeS000G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E0LogY) * q11EdgeS000G028082E0LogP6) / ((1 : Rat) - (q11EdgeS000G028082E0LogY ^ 2))))) + ((q11EdgeS000G028082E0LogUp - q11EdgeS000G028082E0LogDown) / q11EdgeS000G028082E0LogDown)) + ((q11EdgeS000G028082E0LogK : Rat) * L2.hi))) = q11EdgeS000G028082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082E0LogValue : QI := ⟨((965195892641 : Rat) / 549755813888), ((1930391785495 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082E0LogValue_exact : logI q11EdgeS000G028082E0LogArgument = q11EdgeS000G028082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082E0LogArgument q11EdgeS000G028082E0LogK q11EdgeS000G028082E0LogPositive q11EdgeS000G028082E0LogValue q11EdgeS000G028082E0LogK_exact q11EdgeS000G028082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E0LogArgument = N3.frac (144823050195657649906766853520116701151783761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (144823050195657649906766853520116701151783761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144823050195657649906766853520116701151783760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082E0LogPositive.lo = N3.frac (965195892641) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G028082E0LogPositive.hi = N3.frac (1930391785495) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082E0LogValue.lo = N3.frac (965195892641) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G028082E0LogValue.hi = N3.frac (1930391785495) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965195892641 : Int) * 549755813888 = (965195892641 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G028082E0LogPositive.lo = q11EdgeS000G028082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930391785495 : Int) * 1099511627776 = (1930391785495 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082E0LogPositive.hi = q11EdgeS000G028082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082E0AtanMagnitude : Rat := ((12031641038488341170569 : Rat) / 250328018050000000000)
def q11EdgeS000G028082E0AtanReduced : Rat := ((250328018050000000000 : Rat) / 12031641038488341170569)
def q11EdgeS000G028082E0AtanRatio : Rat := ((250328018050000000000 : Rat) / 12031641038488341170569)
def q11EdgeS000G028082E0AtanDown : Rat := ((2859528531 : Rat) / 137438953472)
def q11EdgeS000G028082E0AtanUp : Rat := ((22876228249 : Rat) / 1099511627776)
def q11EdgeS000G028082E0AtanIndex : Nat := 0
theorem q11EdgeS000G028082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082E0AtanArgument = q11EdgeS000G028082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082E0AtanArgument = N3.frac (12031641038488341170569) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (12031641038488341170569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031641038488341170569 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082E0AtanMagnitude = N3.frac (12031641038488341170569) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031641038488341170569 : Int) * 250328018050000000000 = (12031641038488341170569 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082E0AtanArgument = q11EdgeS000G028082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082E0AtanMagnitude = q11EdgeS000G028082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G028082E0AtanMagnitude = N3.frac (12031641038488341170569) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (12031641038488341170569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11781313020438341170568 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (12031641038488341170569 : Int) = (250328018050000000000 : Int) * 1 * (12031641038488341170569 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082E0AtanMagnitude) = N3.frac (250328018050000000000) (12031641038488341170569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082E0AtanReduced = N3.frac (250328018050000000000) (12031641038488341170569) := rfl
  have hInt14 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 12031641038488341170569 = (250328018050000000000 : Int) * 12031641038488341170569 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082E0AtanMagnitude) = q11EdgeS000G028082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082E0AtanIndex_exact : atIdx q11EdgeS000G028082E0AtanReduced = q11EdgeS000G028082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G028082E0AtanReduced = N3.frac (250328018050000000000) (12031641038488341170569) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031641038488341170569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031641038488341170568 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 12031641038488341170569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10029016894088341170568 rfl
  have hBridge13 : q11EdgeS000G028082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082E0AtanIndex]
theorem q11EdgeS000G028082E0AtanRatio_exact : (q11EdgeS000G028082E0AtanReduced - (q11EdgeS000G028082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082E0AtanReduced * ((q11EdgeS000G028082E0AtanIndex : Rat) / 4)) = q11EdgeS000G028082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G028082E0AtanReduced = N3.frac (250328018050000000000) (12031641038488341170569) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 12031641038488341170569) * (12031641038488341170569 : Int) = (250328018050000000000 : Int) * 12031641038488341170569 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082E0AtanReduced - ((q11EdgeS000G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (12031641038488341170569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031641038488341170569 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082E0AtanReduced * ((q11EdgeS000G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082E0AtanReduced * ((q11EdgeS000G028082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (12031641038488341170569 : Int) = (250328018050000000000 : Int) * 12031641038488341170569 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082E0AtanReduced - ((q11EdgeS000G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082E0AtanReduced * ((q11EdgeS000G028082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (12031641038488341170569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082E0AtanRatio = N3.frac (250328018050000000000) (12031641038488341170569) := rfl
  have hInt35 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031641038488341170569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 12031641038488341170569 = (250328018050000000000 : Int) * 12031641038488341170569 := rfl
  have hBridge38 : ((q11EdgeS000G028082E0AtanReduced - ((q11EdgeS000G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082E0AtanReduced * ((q11EdgeS000G028082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082E0AtanDown_exact : rdn q11EdgeS000G028082E0AtanRatio = q11EdgeS000G028082E0AtanDown := by
  have hBridge1 : q11EdgeS000G028082E0AtanRatio = N3.frac (250328018050000000000) (12031641038488341170569) := rfl
  have hInt2 : 0 < (12031641038488341170569 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22876228248 : Int) * 12031641038488341170569 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9632363851968055966888 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((22876228248 : Int)+1) * 12031641038488341170569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2399277186520285203680 rfl
  have hBridge5 : (rdn q11EdgeS000G028082E0AtanRatio) = N3.frac (22876228248) 1099511627776 := root129_rdn_cert (22876228248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22876228248 : Int) * 137438953472 = (2859528531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082E0AtanRatio) = q11EdgeS000G028082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082E0AtanUp_exact : rup q11EdgeS000G028082E0AtanRatio = q11EdgeS000G028082E0AtanUp := by
  have hBridge1 : q11EdgeS000G028082E0AtanRatio = N3.frac (250328018050000000000) (12031641038488341170569) := rfl
  have hInt2 : 0 < (12031641038488341170569 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22876228249 : Int)-1) * 12031641038488341170569 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9632363851968055966887 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (22876228249 : Int) * 12031641038488341170569 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2399277186520285203681 rfl
  have hBridge5 : (rup q11EdgeS000G028082E0AtanRatio) = N3.frac (22876228249) 1099511627776 := root129_rup_cert (22876228249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082E0AtanUp = N3.frac (22876228249) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22876228249 : Int) * 1099511627776 = (22876228249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082E0AtanRatio) = q11EdgeS000G028082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082E0AtanH0 : Rat := ((925755862336879053114057654892085477372015628448158093251088856763422102637796531026292760071301946511967584072133 : Rat) / (385 * 2 ^ 370))
def q11EdgeS000G028082E0AtanH1 : Rat := ((49003451192814680113475929044156097836086134074340172522799162470193741833997956510791130761 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS000G028082E0AtanH2 : Rat := ((518818558436196796290498413043266416364769722651505317227535897601653 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G028082E0AtanH3 : Rat := ((3923610154632541095581707119168852862925212791 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G028082E0AtanH4 : Rat := ((207710533115487962240975 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G028082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082E0AtanP1 : Rat := ((8176903419603017961 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G028082E0AtanP2 : Rat := ((66861749533515528815402247979288597521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G028082E0AtanP3 : Rat := ((546722068401243618532848896710231383228466804606663074681 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G028082E0AtanP4 : Rat := ((4470493550682564035154204364032209203017252809268867895210216608647127345441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G028082E0AtanP5 : Rat := ((36554794001889495548335099779210312694451044144026859619470588529925307041179632663134174465801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G028082E0AtanP6 : Rat := ((298905020076934105953160990895206559804906798140593441504334161537254817154432058250616991568402865229404583251761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G028082E0AtanH6_exact : hsum (-q11EdgeS000G028082E0AtanDown ^ 2) 6 0 = q11EdgeS000G028082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge8 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (-8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082E0AtanH5_exact : hsum (-q11EdgeS000G028082E0AtanDown ^ 2) 5 1 = q11EdgeS000G028082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge8 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (-8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8176903419603017961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH6)) = q11EdgeS000G028082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E0AtanDown ^ 2) 5 0 q11EdgeS000G028082E0AtanH6 q11EdgeS000G028082E0AtanH5 q11EdgeS000G028082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b16fc577aa836f02 : q11EdgeS000G028082E0AtanH4 = N3.frac (207710533115487962240975) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanH4_exact : hsum (-q11EdgeS000G028082E0AtanDown ^ 2) 4 2 = q11EdgeS000G028082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge8 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (-8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E0AtanH4 = N3.frac (207710533115487962240975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b16fc577aa836f02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8176903419603017961 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-8176903419603017961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH5) = N3.frac (-8176903419603017961) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-8176903419603017961 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207710533115487962240975 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH5)) = N3.frac (207710533115487962240975) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207710533115487962240975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207710533115487962240975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH5)) = q11EdgeS000G028082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E0AtanDown ^ 2) 4 1 q11EdgeS000G028082E0AtanH5 q11EdgeS000G028082E0AtanH4 q11EdgeS000G028082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7fcd890e02e21c09 : q11EdgeS000G028082E0AtanH3 = N3.frac (3923610154632541095581707119168852862925212791) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanH3_exact : hsum (-q11EdgeS000G028082E0AtanDown ^ 2) 3 3 = q11EdgeS000G028082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge8 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (-8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E0AtanH3 = N3.frac (3923610154632541095581707119168852862925212791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7fcd890e02e21c09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E0AtanH4 = N3.frac (207710533115487962240975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b16fc577aa836f02
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8176903419603017961 : Int) * (207710533115487962240975 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-188714329835511046939899545322680303905775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH4) = N3.frac (-188714329835511046939899545322680303905775) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-188714329835511046939899545322680303905775 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3923610154632541095581707119168852862925212791 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH4)) = N3.frac (3923610154632541095581707119168852862925212791) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3923610154632541095581707119168852862925212791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3923610154632541095581707119168852862925212791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH4)) = q11EdgeS000G028082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E0AtanDown ^ 2) 3 2 q11EdgeS000G028082E0AtanH4 q11EdgeS000G028082E0AtanH3 q11EdgeS000G028082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0ecf5801a1f3c79c : q11EdgeS000G028082E0AtanH2 = N3.frac (518818558436196796290498413043266416364769722651505317227535897601653) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanH2_exact : hsum (-q11EdgeS000G028082E0AtanDown ^ 2) 2 4 = q11EdgeS000G028082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge8 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (-8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E0AtanH2 = N3.frac (518818558436196796290498413043266416364769722651505317227535897601653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0ecf5801a1f3c79c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E0AtanH3 = N3.frac (3923610154632541095581707119168852862925212791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7fcd890e02e21c09
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8176903419603017961 : Int) * (3923610154632541095581707119168852862925212791 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-32082981290603951368325476372294820549061496480140606741719939151 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH3) = N3.frac (-32082981290603951368325476372294820549061496480140606741719939151) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-32082981290603951368325476372294820549061496480140606741719939151 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518818558436196796290498413043266416364769722651505317227535897601653 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH3)) = N3.frac (518818558436196796290498413043266416364769722651505317227535897601653) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518818558436196796290498413043266416364769722651505317227535897601653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518818558436196796290498413043266416364769722651505317227535897601653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH3)) = q11EdgeS000G028082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E0AtanDown ^ 2) 2 3 q11EdgeS000G028082E0AtanH3 q11EdgeS000G028082E0AtanH2 q11EdgeS000G028082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1155aa465e609d6d : q11EdgeS000G028082E0AtanH1 = N3.frac (49003451192814680113475929044156097836086134074340172522799162470193741833997956510791130761) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanH1_exact : hsum (-q11EdgeS000G028082E0AtanDown ^ 2) 1 5 = q11EdgeS000G028082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge8 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (-8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E0AtanH1 = N3.frac (49003451192814680113475929044156097836086134074340172522799162470193741833997956510791130761) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1155aa465e609d6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E0AtanH2 = N3.frac (518818558436196796290498413043266416364769722651505317227535897601653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0ecf5801a1f3c79c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8176903419603017961 : Int) * (518818558436196796290498413043266416364769722651505317227535897601653 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-4242329244630445786181777731521388071608049415472836044322364132019397185777660582289533 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH2) = N3.frac (-4242329244630445786181777731521388071608049415472836044322364132019397185777660582289533) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-4242329244630445786181777731521388071608049415472836044322364132019397185777660582289533 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49003451192814680113475929044156097836086134074340172522799162470193741833997956510791130761 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH2)) = N3.frac (49003451192814680113475929044156097836086134074340172522799162470193741833997956510791130761) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49003451192814680113475929044156097836086134074340172522799162470193741833997956510791130761 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49003451192814680113475929044156097836086134074340172522799162470193741833997956510791130761 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH2)) = q11EdgeS000G028082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E0AtanDown ^ 2) 1 4 q11EdgeS000G028082E0AtanH2 q11EdgeS000G028082E0AtanH1 q11EdgeS000G028082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85b73b0f2cc6eafb : q11EdgeS000G028082E0AtanH0 = N3.frac (925755862336879053114057654892085477372015628448158093251088856763422102637796531026292760071301946511967584072133) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanH0_exact : hsum (-q11EdgeS000G028082E0AtanDown ^ 2) 0 6 = q11EdgeS000G028082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge8 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (-8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E0AtanH0 = N3.frac (925755862336879053114057654892085477372015628448158093251088856763422102637796531026292760071301946511967584072133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_85b73b0f2cc6eafb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E0AtanH1 = N3.frac (49003451192814680113475929044156097836086134074340172522799162470193741833997956510791130761) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1155aa465e609d6d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8176903419603017961 : Int) * (49003451192814680113475929044156097836086134074340172522799162470193741833997956510791130761 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-133565495876958649091175586142752300573459633457932576553535853435983423386701724835933051909266971342460866107 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH1) = N3.frac (-133565495876958649091175586142752300573459633457932576553535853435983423386701724835933051909266971342460866107) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-133565495876958649091175586142752300573459633457932576553535853435983423386701724835933051909266971342460866107 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925755862336879053114057654892085477372015628448158093251088856763422102637796531026292760071301946511967584072133 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH1)) = N3.frac (925755862336879053114057654892085477372015628448158093251088856763422102637796531026292760071301946511967584072133) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925755862336879053114057654892085477372015628448158093251088856763422102637796531026292760071301946511967584072133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925755862336879053114057654892085477372015628448158093251088856763422102637796531026292760071301946511967584072133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082E0AtanDown ^ 2)) * q11EdgeS000G028082E0AtanH1)) = q11EdgeS000G028082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E0AtanDown ^ 2) 0 5 q11EdgeS000G028082E0AtanH1 q11EdgeS000G028082E0AtanH0 q11EdgeS000G028082E0AtanH1_exact hBridge33
theorem q11EdgeS000G028082E0AtanP0_exact : (q11EdgeS000G028082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_697001b271476a20 : q11EdgeS000G028082E0AtanP1 = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanP1_exact : (q11EdgeS000G028082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G028082E0AtanP1 = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_697001b271476a20
  have hBridge2 : q11EdgeS000G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge10 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8176903419603017961 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E0AtanP0 * (q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8176903419603017961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (8176903419603017961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E0AtanP0 * (q11EdgeS000G028082E0AtanDown ^ 2)) = q11EdgeS000G028082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0AtanDown ^ 2) 0 q11EdgeS000G028082E0AtanP0 q11EdgeS000G028082E0AtanP1 q11EdgeS000G028082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a04c76b58f69091 : q11EdgeS000G028082E0AtanP2 = N3.frac (66861749533515528815402247979288597521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanP2_exact : (q11EdgeS000G028082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G028082E0AtanP2 = N3.frac (66861749533515528815402247979288597521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9a04c76b58f69091
  have hBridge2 : q11EdgeS000G028082E0AtanP1 = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_697001b271476a20
  have hBridge3 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge10 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8176903419603017961 : Int) * (8176903419603017961 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (66861749533515528815402247979288597521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E0AtanP1 * (q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (66861749533515528815402247979288597521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66861749533515528815402247979288597521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (66861749533515528815402247979288597521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E0AtanP1 * (q11EdgeS000G028082E0AtanDown ^ 2)) = q11EdgeS000G028082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0AtanDown ^ 2) 1 q11EdgeS000G028082E0AtanP1 q11EdgeS000G028082E0AtanP2 q11EdgeS000G028082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cba951ee98fb7be0 : q11EdgeS000G028082E0AtanP3 = N3.frac (546722068401243618532848896710231383228466804606663074681) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanP3_exact : (q11EdgeS000G028082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G028082E0AtanP3 = N3.frac (546722068401243618532848896710231383228466804606663074681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cba951ee98fb7be0
  have hBridge2 : q11EdgeS000G028082E0AtanP2 = N3.frac (66861749533515528815402247979288597521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9a04c76b58f69091
  have hBridge3 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge10 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66861749533515528815402247979288597521 : Int) * (8176903419603017961 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (546722068401243618532848896710231383228466804606663074681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E0AtanP2 * (q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (546722068401243618532848896710231383228466804606663074681) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (546722068401243618532848896710231383228466804606663074681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (546722068401243618532848896710231383228466804606663074681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E0AtanP2 * (q11EdgeS000G028082E0AtanDown ^ 2)) = q11EdgeS000G028082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0AtanDown ^ 2) 2 q11EdgeS000G028082E0AtanP2 q11EdgeS000G028082E0AtanP3 q11EdgeS000G028082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_04e0f7f33583b4b8 : q11EdgeS000G028082E0AtanP4 = N3.frac (4470493550682564035154204364032209203017252809268867895210216608647127345441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanP4_exact : (q11EdgeS000G028082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G028082E0AtanP4 = N3.frac (4470493550682564035154204364032209203017252809268867895210216608647127345441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_04e0f7f33583b4b8
  have hBridge2 : q11EdgeS000G028082E0AtanP3 = N3.frac (546722068401243618532848896710231383228466804606663074681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cba951ee98fb7be0
  have hBridge3 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge10 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (546722068401243618532848896710231383228466804606663074681 : Int) * (8176903419603017961 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (4470493550682564035154204364032209203017252809268867895210216608647127345441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E0AtanP3 * (q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (4470493550682564035154204364032209203017252809268867895210216608647127345441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4470493550682564035154204364032209203017252809268867895210216608647127345441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (4470493550682564035154204364032209203017252809268867895210216608647127345441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E0AtanP3 * (q11EdgeS000G028082E0AtanDown ^ 2)) = q11EdgeS000G028082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0AtanDown ^ 2) 3 q11EdgeS000G028082E0AtanP3 q11EdgeS000G028082E0AtanP4 q11EdgeS000G028082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_57770b1c240115d8 : q11EdgeS000G028082E0AtanP5 = N3.frac (36554794001889495548335099779210312694451044144026859619470588529925307041179632663134174465801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanP5_exact : (q11EdgeS000G028082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G028082E0AtanP5 = N3.frac (36554794001889495548335099779210312694451044144026859619470588529925307041179632663134174465801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_57770b1c240115d8
  have hBridge2 : q11EdgeS000G028082E0AtanP4 = N3.frac (4470493550682564035154204364032209203017252809268867895210216608647127345441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_04e0f7f33583b4b8
  have hBridge3 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge10 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4470493550682564035154204364032209203017252809268867895210216608647127345441 : Int) * (8176903419603017961 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (36554794001889495548335099779210312694451044144026859619470588529925307041179632663134174465801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E0AtanP4 * (q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (36554794001889495548335099779210312694451044144026859619470588529925307041179632663134174465801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36554794001889495548335099779210312694451044144026859619470588529925307041179632663134174465801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (36554794001889495548335099779210312694451044144026859619470588529925307041179632663134174465801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E0AtanP4 * (q11EdgeS000G028082E0AtanDown ^ 2)) = q11EdgeS000G028082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0AtanDown ^ 2) 4 q11EdgeS000G028082E0AtanP4 q11EdgeS000G028082E0AtanP5 q11EdgeS000G028082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03da32a0f030b3d4 : q11EdgeS000G028082E0AtanP6 = N3.frac (298905020076934105953160990895206559804906798140593441504334161537254817154432058250616991568402865229404583251761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanP6_exact : (q11EdgeS000G028082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G028082E0AtanP6 = N3.frac (298905020076934105953160990895206559804906798140593441504334161537254817154432058250616991568402865229404583251761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_03da32a0f030b3d4
  have hBridge2 : q11EdgeS000G028082E0AtanP5 = N3.frac (36554794001889495548335099779210312694451044144026859619470588529925307041179632663134174465801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_57770b1c240115d8
  have hBridge3 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2859528531 : Int) * (2859528531 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8176903419603017961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E0AtanDown ^ 2) = (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanDown) := pow_two q11EdgeS000G028082E0AtanDown
  have hBridge10 : (q11EdgeS000G028082E0AtanDown ^ 2) = N3.frac (8176903419603017961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36554794001889495548335099779210312694451044144026859619470588529925307041179632663134174465801 : Int) * (8176903419603017961 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (298905020076934105953160990895206559804906798140593441504334161537254817154432058250616991568402865229404583251761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E0AtanP5 * (q11EdgeS000G028082E0AtanDown ^ 2)) = N3.frac (298905020076934105953160990895206559804906798140593441504334161537254817154432058250616991568402865229404583251761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298905020076934105953160990895206559804906798140593441504334161537254817154432058250616991568402865229404583251761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (298905020076934105953160990895206559804906798140593441504334161537254817154432058250616991568402865229404583251761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E0AtanP5 * (q11EdgeS000G028082E0AtanDown ^ 2)) = q11EdgeS000G028082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E0AtanDown ^ 2) 5 q11EdgeS000G028082E0AtanP5 q11EdgeS000G028082E0AtanP6 q11EdgeS000G028082E0AtanP5_exact hBridge19
def q11EdgeS000G028082E0AtanSeries : QI := ⟨((650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Rat) / (5005 * 2 ^ 481)), ((650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G028082E0AtanShifted : QI := ⟨((650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Rat) / (5005 * 2 ^ 481)), ((650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G028082E0AtanPositive : QI := ⟨((923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321 : Rat) / (95462799072265625 * 2 ^ 481)), ((923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G028082E0AtanValue : QI := ⟨((426058974493 : Rat) / 274877906944), ((852117948987 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_901ea00a41cafd35 : q11EdgeS000G028082E0AtanSeries.lo = N3.frac (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06ba59d1685a680c : q11EdgeS000G028082E0AtanSeries.hi = N3.frac (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanSeries_exact : atser q11EdgeS000G028082E0AtanRatio = q11EdgeS000G028082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082E0AtanRatio q11EdgeS000G028082E0AtanDown q11EdgeS000G028082E0AtanUp q11EdgeS000G028082E0AtanH0 q11EdgeS000G028082E0AtanP6 q11EdgeS000G028082E0AtanSeries
    q11EdgeS000G028082E0AtanDown_exact q11EdgeS000G028082E0AtanUp_exact q11EdgeS000G028082E0AtanH0_exact q11EdgeS000G028082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E0AtanDown = N3.frac (2859528531) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G028082E0AtanUp = N3.frac (22876228249) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082E0AtanH0 = N3.frac (925755862336879053114057654892085477372015628448158093251088856763422102637796531026292760071301946511967584072133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_85b73b0f2cc6eafb
  have hBridge7 : q11EdgeS000G028082E0AtanP6 = N3.frac (298905020076934105953160990895206559804906798140593441504334161537254817154432058250616991568402865229404583251761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_03da32a0f030b3d4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (2859528531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2859528531 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2859528531 : Int) * (925755862336879053114057654892085477372015628448158093251088856763422102637796531026292760071301946511967584072133 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (2647225301092813985875912261342870148636033590525403322050047132731177819688789539442510858582625510366807239601405475526623 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanH0) = N3.frac (2647225301092813985875912261342870148636033590525403322050047132731177819688789539442510858582625510366807239601405475526623) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2859528531 : Int) * (298905020076934105953160990895206559804906798140593441504334161537254817154432058250616991568402865229404583251761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (854727432969120890980040803101074388900488783078884695253123095073742969070286703668693235743234431225630265950575335493091 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanP6) = N3.frac (854727432969120890980040803101074388900488783078884695253123095073742969070286703668693235743234431225630265950575335493091) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (854727432969120890980040803101074388900488783078884695253123095073742969070286703668693235743234431225630265950575335493091 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (854727432969120890980040803101074388900488783078884695253123095073742969070286703668693235743234431225630265950575335493091 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanP6) / (13 : Rat)) = N3.frac (854727432969120890980040803101074388900488783078884695253123095073742969070286703668693235743234431225630265950575335493091) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2647225301092813985875912261342870148636033590525403322050047132731177819688789539442510858582625510366807239601405475526623 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (854727432969120890980040803101074388900488783078884695253123095073742969070286703668693235743234431225630265950575335493091 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanH0) - ((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanP6) / (13 : Rat))) = N3.frac (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2647225301092813985875912261342870148636033590525403322050047132731177819688789539442510858582625510366807239601405475526623 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (854727432969120890980040803101074388900488783078884695253123095073742969070286703668693235743234431225630265950575335493091 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (650060737793230896633169547092895447823312073403505600521349105412122852188487395765312665989347655110641022122544922209245062061173160466720727651 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanH0) + ((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanP6) / (13 : Rat))) = N3.frac (650060737793230896633169547092895447823312073403505600521349105412122852188487395765312665989347655110641022122544922209245062061173160466720727651) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22876228249 : Int) * 137438953472 - (2859528531 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G028082E0AtanUp - q11EdgeS000G028082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((650060737793230896633169547092895447823312073403505600521349105412122852188487395765312665989347655110641022122544922209245062061173160466720727651 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanH0) + ((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G028082E0AtanUp - q11EdgeS000G028082E0AtanDown)) = N3.frac (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082E0AtanSeries.lo = N3.frac (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_901ea00a41cafd35
  have hBridge52 : q11EdgeS000G028082E0AtanSeries.hi = N3.frac (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_06ba59d1685a680c
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanH0) - ((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanP6) / (13 : Rat))) = q11EdgeS000G028082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanH0) + ((q11EdgeS000G028082E0AtanDown * q11EdgeS000G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G028082E0AtanUp - q11EdgeS000G028082E0AtanDown)) = q11EdgeS000G028082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f1a24aa6decdb7ec : q11EdgeS000G028082E0AtanShifted.lo = N3.frac (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8eb06bb9a0b83529 : q11EdgeS000G028082E0AtanShifted.hi = N3.frac (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanShifted_exact : atanS q11EdgeS000G028082E0AtanReduced = q11EdgeS000G028082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082E0AtanReduced q11EdgeS000G028082E0AtanRatio q11EdgeS000G028082E0AtanIndex q11EdgeS000G028082E0AtanSeries q11EdgeS000G028082E0AtanShifted
    q11EdgeS000G028082E0AtanIndex_exact q11EdgeS000G028082E0AtanRatio_exact q11EdgeS000G028082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E0AtanSeries.lo = N3.frac (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_901ea00a41cafd35
  have hBridge5 : q11EdgeS000G028082E0AtanSeries.hi = N3.frac (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_06ba59d1685a680c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082E0AtanSeries.lo) = N3.frac (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082E0AtanSeries.hi) = N3.frac (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082E0AtanShifted.lo = N3.frac (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1a24aa6decdb7ec
  have hBridge17 : q11EdgeS000G028082E0AtanShifted.hi = N3.frac (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8eb06bb9a0b83529
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082E0AtanSeries.lo) = q11EdgeS000G028082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082E0AtanSeries.hi) = q11EdgeS000G028082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e1e10b96a30eaad4 : q11EdgeS000G028082E0AtanPositive.lo = N3.frac (923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a698f9a000a5cd8 : q11EdgeS000G028082E0AtanPositive.hi = N3.frac (923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E0AtanPositive_exact : atanP q11EdgeS000G028082E0AtanMagnitude = q11EdgeS000G028082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082E0AtanMagnitude q11EdgeS000G028082E0AtanReduced q11EdgeS000G028082E0AtanShifted q11EdgeS000G028082E0AtanPositive
    q11EdgeS000G028082E0AtanReduced_exact q11EdgeS000G028082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E0AtanMagnitude = N3.frac (12031641038488341170569) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (12031641038488341170569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11781313020438341170568 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082E0AtanShifted.lo = N3.frac (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1a24aa6decdb7ec
  have hBridge24 : q11EdgeS000G028082E0AtanShifted.hi = N3.frac (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8eb06bb9a0b83529
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (650060737821651426438634488399140492030182875703817905288849315503598308804886611679434201975656922367065917791541925495490079409277384538214605411 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082E0AtanShifted.hi) = N3.frac (923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (650060737793230896632511406969509224737257441985117773241895729049152110973142490982105883903163534348816128331022631697201326756391217458391047581 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082E0AtanShifted.lo) = N3.frac (923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082E0AtanPositive.lo = N3.frac (923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e1e10b96a30eaad4
  have hBridge46 : q11EdgeS000G028082E0AtanPositive.hi = N3.frac (923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6a698f9a000a5cd8
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082E0AtanShifted.hi) = q11EdgeS000G028082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082E0AtanShifted.lo) = q11EdgeS000G028082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082E0AtanValue_exact : atanI q11EdgeS000G028082E0AtanArgument = q11EdgeS000G028082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082E0AtanArgument q11EdgeS000G028082E0AtanMagnitude q11EdgeS000G028082E0AtanPositive q11EdgeS000G028082E0AtanValue
    q11EdgeS000G028082E0AtanMagnitude_exact q11EdgeS000G028082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E0AtanArgument = N3.frac (12031641038488341170569) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (12031641038488341170569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031641038488341170569 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082E0AtanPositive.lo = N3.frac (923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e1e10b96a30eaad4
  have hBridge10 : q11EdgeS000G028082E0AtanPositive.hi = N3.frac (923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6a698f9a000a5cd8
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1704235897972 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 387793664769469338618765749966770431059289349881760753888002658862195784407959183844099988248818150892597670633770053247430839769285153045679508599329765873156096 rfl
  have hInt13 : (923829786946774028070842408612183367289919032124640119507502584979234867167812501265096518129536200391727349119475562259623890106487588982854886483379426780265321 : Int) * 1099511627776 < ((1704235897972 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 208228044456434787283978319518504736797756155795965252049576709077752700119358890523504536204641677127686363723783052968683857430530134275715691400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G028082E0AtanPositive.lo) = N3.frac (1704235897972) 1099511627776 := root129_rdn_cert (1704235897972 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1704235897974 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 387793668059935535883200407023629741467064788798221513440678671947400421431305808701231229925997509957613277860943059878059084287557679029717187045711621990121471 rfl
  have hInt17 : (923829786947316106660517674808871955975404383211635208192532013909418811944962558610040102068142894752560919789009235869449750903521138645554409055186303509841047 : Int) * 1099511627776 ≤ (1704235897974 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 208228041165968590019543662461645426389980716879504492496900695992548063096012265666373294527462318062670756496610046338055612912257608291678012954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G028082E0AtanPositive.hi) = N3.frac (1704235897974) 1099511627776 := root129_rup_cert (1704235897974 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082E0AtanValue.lo = N3.frac (426058974493) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G028082E0AtanValue.hi = N3.frac (852117948987) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704235897972 : Int) * 274877906944 = (426058974493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082E0AtanPositive.lo) = q11EdgeS000G028082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704235897974 : Int) * 549755813888 = (852117948987 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082E0AtanPositive.hi) = q11EdgeS000G028082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082E0 : EV := ⟨⟨((-14860655887 : Rat) / 68719476736), ((-237770493935 : Rat) / 1099511627776)⟩, ⟨((965195892641 : Rat) / 1099511627776), ((1930391785495 : Rat) / 2199023255552)⟩, ⟨((426058974493 : Rat) / 274877906944), ((852117948987 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G028082E0AtU_exact : edge q11EdgeS000G028082E0U q11EdgeS000G028082Y = q11EdgeS000G028082E0 := by
  refine q11Edge082_exact q11EdgeS000G028082E0U q11EdgeS000G028082Y q11EdgeS000G028082E0LogArgument q11EdgeS000G028082E0AtanArgument q11EdgeS000G028082E0LogValue q11EdgeS000G028082E0AtanValue q11EdgeS000G028082E0
    q11EdgeS000G028082E0LogArgument_exact q11EdgeS000G028082E0AtanArgument_exact q11EdgeS000G028082E0LogValue_exact q11EdgeS000G028082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E0U = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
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
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (12031641038488341170569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031641038488341170569 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082E0LogValue.lo = N3.frac (965195892641) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G028082E0LogValue.hi = N3.frac (1930391785495) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965195892641 : Int) * (1099511627776 : Int) = (965195892641 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.lo) = N3.frac (965195892641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930391785495 : Int) * (2199023255552 : Int) = (1930391785495 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.hi) = N3.frac (1930391785495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082E0AtanValue.lo = N3.frac (426058974493) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G028082E0AtanValue.hi = N3.frac (852117948987) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965195892641 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134315735135 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134315735135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1100037170194099777829083283456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031641038488341170569 : Int) * (-134315735135 : Int) * (1100037170194099777829083283456000 : Int) = (-323207742192999274690332332248363 : Int) * 5002389890224093405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.lo) - (1 : Rat))) = N3.frac (-323207742192999274690332332248363) (1100037170194099777829083283456000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (426058974493 : Int) * (2148510098035351128572428288 : Int) = (166647654151950302497890625 : Int) * 1000477978044818681 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082E0AtanValue.lo) = N3.frac (166647654151950302497890625) (2148510098035351128572428288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1100037170194099777829083283456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1100037170194099777829083283456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-323207742192999274690332332248363 : Int) * 2148510098035351128572428288 + (166647654151950302497890625 : Int) * 1100037170194099777829083283456000) * (1100037170194099777829083283456000 : Int) = (-237884143267200719811412332248363 : Int) * 1100037170194099777829083283456000 * 2148510098035351128572428288 := rfl
  have hBridge57 : ((q11EdgeS000G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E0AtanValue.lo)) = N3.frac (-237884143267200719811412332248363) (1100037170194099777829083283456000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930391785495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268631470057 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268631470057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031641038488341170569 : Int) * (-268631470057 : Int) * (11000371701940997778290832834560000 : Int) = (-3232077419367253205705306653152433 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3232077419367253205705306653152433) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (852117948987 : Int) * (4297020196070702257144856576 : Int) = (333295308304291742523984375 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082E0AtanValue.hi) = N3.frac (333295308304291742523984375) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3232077419367253205705306653152433 : Int) * 4297020196070702257144856576 + (333295308304291742523984375 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-2378841430108266344843906653152433 : Int) * 11000371701940997778290832834560000 * 4297020196070702257144856576 := rfl
  have hBridge77 : ((q11EdgeS000G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E0AtanValue.hi)) = N3.frac (-2378841430108266344843906653152433) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1100037170194099777829083283456000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-237770494192 : Int) * 1100037170194099777829083283456000 ≤ (-237884143267200719811412332248363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 801262386213672045740997646221312 rfl
  have hInt80 : (-237884143267200719811412332248363 : Int) * 1099511627776 < ((-237770494192 : Int)+1) * 1100037170194099777829083283456000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298774783980427732088085637234687 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E0AtanValue.lo))) = N3.frac (-237770494192) 1099511627776 := root129_rdn_cert (-237770494192 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-237770493935 : Int)-1) * 11000371701940997778290832834560000 < (-2378841430108266344843906653152433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10780346940208392091510321543380991 rfl
  have hInt84 : (-2378841430108266344843906653152433 : Int) * 1099511627776 ≤ (-237770493935 : Int) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220024761732605686780511291179008 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E0AtanValue.hi))) = N3.frac (-237770493935) 1099511627776 := root129_rup_cert (-237770493935 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082E0.g.lo = N3.frac (-14860655887) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-237770494192 : Int) * 68719476736 = (-14860655887 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E0AtanValue.lo))) = q11EdgeS000G028082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082E0.g.hi = N3.frac (-237770493935) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-237770493935 : Int) * 1099511627776 = (-237770493935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E0AtanValue.hi))) = q11EdgeS000G028082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082E0.l.lo = N3.frac (965195892641) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965195892641 : Int) * 1099511627776 = (965195892641 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.lo) = q11EdgeS000G028082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082E0.l.hi = N3.frac (1930391785495) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930391785495 : Int) * 2199023255552 = (1930391785495 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E0LogValue.hi) = q11EdgeS000G028082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082E0.a.lo = N3.frac (426058974493) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426058974493 : Int) * 274877906944 = (426058974493 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G028082E0AtanValue.lo = q11EdgeS000G028082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082E0.a.hi = N3.frac (852117948987) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852117948987 : Int) * 549755813888 = (852117948987 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G028082E0AtanValue.hi = q11EdgeS000G028082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082E0_exact : edge (q11EdgeS000G028082X) q11EdgeS000G028082Y = q11EdgeS000G028082E0 := by
  rw [q11EdgeS000G028082E0U_exact]
  exact q11EdgeS000G028082E0AtU_exact

end Li2Lean.P0.Q11Data
end
