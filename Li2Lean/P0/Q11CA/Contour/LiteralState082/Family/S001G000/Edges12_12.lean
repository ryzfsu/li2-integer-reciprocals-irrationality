/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082F03U : Rat := ((7387042948640811178941 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082F03LogArgument : Rat := ((54576315052232446846307624283191754321881481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082F03AtanArgument : Rat := ((2462347649546937059647 : Rat) / 29648921975000000000)
theorem q11EdgeS001G000082F03U_exact : q11EdgeS001G000082X + frequencyEdge 3 = q11EdgeS001G000082F03U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 2 + (7 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (7387042948640811178941 : Int) * 1251206922395609045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G000082X + frequencyEdge 3) = N3.frac (7387042948640811178941) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082F03U = N3.frac (7387042948640811178941) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7387042948640811178941 : Int) * 1251206922395609045000 = (7387042948640811178941 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X + frequencyEdge 3) = q11EdgeS001G000082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082F03LogArgument_exact : q11EdgeS001G000082F03U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082F03LogArgument := by
  have hBridge1 : q11EdgeS001G000082F03U = N3.frac (7387042948640811178941) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7387042948640811178941 : Int) * (7387042948640811178941 : Int) * (1565518762650691635176125496485812025000000 : Int) = (54568403525063930105201999283191754321881481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082F03U * q11EdgeS001G000082F03U) = N3.frac (54568403525063930105201999283191754321881481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03U ^ 2) = (q11EdgeS001G000082F03U * q11EdgeS001G000082F03U) := pow_two q11EdgeS001G000082F03U
  have hBridge8 : (q11EdgeS001G000082F03U ^ 2) = N3.frac (54568403525063930105201999283191754321881481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54568403525063930105201999283191754321881481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (54576315052232446846307624283191754321881481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082F03U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (54576315052232446846307624283191754321881481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082F03LogArgument = N3.frac (54576315052232446846307624283191754321881481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54576315052232446846307624283191754321881481 : Int) * 1565518762650691635176125496485812025000000 = (54576315052232446846307624283191754321881481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082F03U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082F03AtanArgument_exact : q11EdgeS001G000082F03U / q11EdgeS001G000082Y = q11EdgeS001G000082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G000082F03U = N3.frac (7387042948640811178941) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7387042948640811178941 : Int) * 250241384479121809 * (29648921975000000000 : Int) = (2462347649546937059647 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082F03U / q11EdgeS001G000082Y) = N3.frac (2462347649546937059647) (29648921975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082F03AtanArgument = N3.frac (2462347649546937059647) (29648921975000000000) := rfl
  have hInt10 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2462347649546937059647 : Int) * 29648921975000000000 = (2462347649546937059647 : Int) * 29648921975000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082F03U / q11EdgeS001G000082Y) = q11EdgeS001G000082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082F03LogK : Int := 5
def q11EdgeS001G000082F03LogDown : Rat := ((299457909899 : Rat) / 274877906944)
def q11EdgeS001G000082F03LogUp : Rat := ((1197831639597 : Rat) / 1099511627776)
def q11EdgeS001G000082F03LogY : Rat := ((24580002955 : Rat) / 574335816843)
theorem q11EdgeS001G000082F03LogK_exact : logRed q11EdgeS001G000082F03LogArgument = q11EdgeS001G000082F03LogK := by
  have hBridge1 : q11EdgeS001G000082F03LogArgument = N3.frac (54576315052232446846307624283191754321881481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-139897150205720989604276395463511638323079 : Int) * 54576315052232446846307624283191754321881481 + (4877022956664811884484601622007045754923321 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082F03LogArgument.num = (54576315052232446846307624283191754321881481 : Int) ∧ q11EdgeS001G000082F03LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (-139897150205720989604276395463511638323079) (4877022956664811884484601622007045754923321) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54576315052232446846307624283191754321881481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54576315052232446846307624283191754321881481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54576315052232446846307624283191754321881481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50096600404822132325636015887545984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54576315052232446846307624283191754321881481 : Int) * 1 * (50096600404822132325636015887545984800000000 : Int) = (54576315052232446846307624283191754321881481 : Int) * 1565518762650691635176125496485812025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082F03LogArgument / pow2z (5 : Int)) = N3.frac (54576315052232446846307624283191754321881481) (50096600404822132325636015887545984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50096600404822132325636015887545984800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50096600404822132325636015887545984799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54576315052232446846307624283191754321881481 : Int) * 3 ≤ (4 : Int) * 50096600404822132325636015887545984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36657456462591188763621190700608676234355557 rfl
  have hBridge42 : (q11EdgeS001G000082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50096600404822132325636015887545984800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50096600404822132325636015887545984799999999 rfl
  have hInt45 : (2 : Int) * 50096600404822132325636015887545984800000000 ≤ (54576315052232446846307624283191754321881481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63535744347053075887650841074483293365644443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G000082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G000082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54576315052232446846307624283191754321881481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G000082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G000082F03LogDown_exact : rdn (q11EdgeS001G000082F03LogArgument / pow2z q11EdgeS001G000082F03LogK) = q11EdgeS001G000082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F03LogArgument = N3.frac (54576315052232446846307624283191754321881481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50096600404822132325636015887545984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54576315052232446846307624283191754321881481 : Int) * 1 * (50096600404822132325636015887545984800000000 : Int) = (54576315052232446846307624283191754321881481 : Int) * 1565518762650691635176125496485812025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F03LogArgument / pow2z q11EdgeS001G000082F03LogK) = N3.frac (54576315052232446846307624283191754321881481) (50096600404822132325636015887545984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50096600404822132325636015887545984800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197831639596 : Int) * 50096600404822132325636015887545984800000000 ≤ (54576315052232446846307624283191754321881481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2175986341632176763278861362496088459616256 rfl
  have hInt18 : (54576315052232446846307624283191754321881481 : Int) * 1099511627776 < ((1197831639596 : Int)+1) * 50096600404822132325636015887545984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47920614063189955562357154525049896340383743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082F03LogArgument / pow2z q11EdgeS001G000082F03LogK)) = N3.frac (1197831639596) 1099511627776 := root129_rdn_cert (1197831639596 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F03LogDown = N3.frac (299457909899) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197831639596 : Int) * 274877906944 = (299457909899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082F03LogArgument / pow2z q11EdgeS001G000082F03LogK)) = q11EdgeS001G000082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F03LogUp_exact : rup (q11EdgeS001G000082F03LogArgument / pow2z q11EdgeS001G000082F03LogK) = q11EdgeS001G000082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F03LogArgument = N3.frac (54576315052232446846307624283191754321881481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50096600404822132325636015887545984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54576315052232446846307624283191754321881481 : Int) * 1 * (50096600404822132325636015887545984800000000 : Int) = (54576315052232446846307624283191754321881481 : Int) * 1565518762650691635176125496485812025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F03LogArgument / pow2z q11EdgeS001G000082F03LogK) = N3.frac (54576315052232446846307624283191754321881481) (50096600404822132325636015887545984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50096600404822132325636015887545984800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197831639597 : Int)-1) * 50096600404822132325636015887545984800000000 < (54576315052232446846307624283191754321881481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2175986341632176763278861362496088459616255 rfl
  have hInt18 : (54576315052232446846307624283191754321881481 : Int) * 1099511627776 ≤ (1197831639597 : Int) * 50096600404822132325636015887545984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47920614063189955562357154525049896340383744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082F03LogArgument / pow2z q11EdgeS001G000082F03LogK)) = N3.frac (1197831639597) 1099511627776 := root129_rup_cert (1197831639597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F03LogUp = N3.frac (1197831639597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197831639597 : Int) * 1099511627776 = (1197831639597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082F03LogArgument / pow2z q11EdgeS001G000082F03LogK)) = q11EdgeS001G000082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F03LogY_exact : logCoordinate q11EdgeS001G000082F03LogDown = q11EdgeS001G000082F03LogY := by
  have hBridge1 : q11EdgeS001G000082F03LogDown = N3.frac (299457909899) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((299457909899 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (24580002955 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082F03LogDown - (1 : Rat)) = N3.frac (24580002955) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((299457909899 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (574335816843 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082F03LogDown + (1 : Rat)) = N3.frac (574335816843) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24580002955 : Int) * 274877906944 * (574335816843 : Int) = (24580002955 : Int) * 274877906944 * (574335816843 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082F03LogDown - (1 : Rat)) / (q11EdgeS001G000082F03LogDown + (1 : Rat))) = N3.frac (24580002955) (574335816843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082F03LogDown = ((q11EdgeS001G000082F03LogDown - (1 : Rat)) / (q11EdgeS001G000082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082F03LogDown = N3.frac (24580002955) (574335816843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt23 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24580002955 : Int) * 574335816843 = (24580002955 : Int) * 574335816843 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082F03LogDown = q11EdgeS001G000082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082F03LogH0 : Rat := ((33432787302987279651106338400993530095818783181341670386844092702851890765116590573581016059887393096559250092877812572 : Rat) / 33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797)
def q11EdgeS001G000082F03LogH1 : Rat := ((33801175415312451836677568195211932513197891864436523302259102836635027537595510950422673318711 : Rat) / 101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653)
def q11EdgeS001G000082F03LogH2 : Rat := ((307476721129162726244457828044536281076170591349732311281116943705010272 : Rat) / 1535372027899250127443019888267979021713928479545660266704038128792301985)
def q11EdgeS001G000082F03LogH3 : Rat := ((133178142204897877611967276618162585838343883279 : Rat) / 930918837411543375458162215689376825246381132053)
def q11EdgeS001G000082F03LogH4 : Rat := ((44863154623497367233844 : Rat) / 403164215066208496372571)
def q11EdgeS001G000082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F03LogP1 : Rat := ((604176545267808732025 : Rat) / 329861630508716042486649)
def q11EdgeS001G000082F03LogP2 : Rat := ((365029297851744533943112224198838260600625 : Rat) / 108808695281868706222382596639018070483343249201)
def q11EdgeS001G000082F03LogP3 : Rat := ((220542140097600968150036530233248951548463633390134896172515625 : Rat) / 35891813639203249732434231154316392715390535885482967273600891322417449)
def q11EdgeS001G000082F03LogP4 : Rat := ((133246388290137626623162537484786088790620137290153044648480692958682060185750390625 : Rat) / 11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401)
def q11EdgeS001G000082F03LogP5 : Rat := ((80504342546548355122574924469683090848862198122765373718057110976485181100466717493673438711429697265625 : Rat) / 3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249)
def q11EdgeS001G000082F03LogP6 : Rat := ((48638835558829852773287743895455291049272654156734535531821679444462527698126485204537163306635416085070796865261640869140625 : Rat) / 1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601)
theorem q11EdgeS001G000082F03LogH6_exact : hsum (q11EdgeS001G000082F03LogY ^ 2) 6 0 = q11EdgeS001G000082F03LogH6 := by
  have hBridge1 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt2 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge6 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge8 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082F03LogH5_exact : hsum (q11EdgeS001G000082F03LogY ^ 2) 5 1 = q11EdgeS001G000082F03LogH5 := by
  have hBridge1 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt2 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge6 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge8 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (604176545267808732025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 329861630508716042486649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH6)) = q11EdgeS001G000082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 5 0 q11EdgeS001G000082F03LogH6 q11EdgeS001G000082F03LogH5 q11EdgeS001G000082F03LogH6_exact hBridge32
theorem q11EdgeS001G000082F03LogH4_exact : hsum (q11EdgeS001G000082F03LogY ^ 2) 4 2 = q11EdgeS001G000082F03LogH4 := by
  have hBridge1 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt2 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge6 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge8 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F03LogH4 = N3.frac (44863154623497367233844) (403164215066208496372571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3628477935595876467353139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (604176545267808732025 : Int) * (1 : Int) * (3628477935595876467353139 : Int) = (604176545267808732025 : Int) * 329861630508716042486649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH5) = N3.frac (604176545267808732025) (3628477935595876467353139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3628477935595876467353139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (403164215066208496372571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3628477935595876467353139 + (604176545267808732025 : Int) * 9) * (403164215066208496372571 : Int) = (44863154623497367233844 : Int) * 9 * 3628477935595876467353139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH5)) = N3.frac (44863154623497367233844) (403164215066208496372571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403164215066208496372571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403164215066208496372571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44863154623497367233844 : Int) * 403164215066208496372571 = (44863154623497367233844 : Int) * 403164215066208496372571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH5)) = q11EdgeS001G000082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 4 1 q11EdgeS001G000082F03LogH5 q11EdgeS001G000082F03LogH4 q11EdgeS001G000082F03LogH5_exact hBridge32
theorem q11EdgeS001G000082F03LogH3_exact : hsum (q11EdgeS001G000082F03LogY ^ 2) 3 3 = q11EdgeS001G000082F03LogH3 := by
  have hBridge1 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt2 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge6 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge8 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F03LogH3 = N3.frac (133178142204897877611967276618162585838343883279) (930918837411543375458162215689376825246381132053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F03LogH4 = N3.frac (44863154623497367233844) (403164215066208496372571) := rfl
  have hInt19 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (403164215066208496372571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132988405344506196494023173669910975035197304579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (604176545267808732025 : Int) * (44863154623497367233844 : Int) * (132988405344506196494023173669910975035197304579 : Int) = (27105265770240159706300421178801543306654100 : Int) * 329861630508716042486649 * 403164215066208496372571 := rfl
  have hBridge23 : ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH4) = N3.frac (27105265770240159706300421178801543306654100) (132988405344506196494023173669910975035197304579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132988405344506196494023173669910975035197304579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (930918837411543375458162215689376825246381132053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132988405344506196494023173669910975035197304579 + (27105265770240159706300421178801543306654100 : Int) * 7) * (930918837411543375458162215689376825246381132053 : Int) = (133178142204897877611967276618162585838343883279 : Int) * 7 * 132988405344506196494023173669910975035197304579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH4)) = N3.frac (133178142204897877611967276618162585838343883279) (930918837411543375458162215689376825246381132053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (930918837411543375458162215689376825246381132053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (930918837411543375458162215689376825246381132053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133178142204897877611967276618162585838343883279 : Int) * 930918837411543375458162215689376825246381132053 = (133178142204897877611967276618162585838343883279 : Int) * 930918837411543375458162215689376825246381132053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH4)) = q11EdgeS001G000082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 3 2 q11EdgeS001G000082F03LogH4 q11EdgeS001G000082F03LogH3 q11EdgeS001G000082F03LogH4_exact hBridge32
theorem q11EdgeS001G000082F03LogH2_exact : hsum (q11EdgeS001G000082F03LogY ^ 2) 2 4 = q11EdgeS001G000082F03LogH2 := by
  have hBridge1 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt2 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge6 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge8 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F03LogH2 = N3.frac (307476721129162726244457828044536281076170591349732311281116943705010272) (1535372027899250127443019888267979021713928479545660266704038128792301985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F03LogH3 = N3.frac (133178142204897877611967276618162585838343883279) (930918837411543375458162215689376825246381132053) := rfl
  have hInt19 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (930918837411543375458162215689376825246381132053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307074405579850025488603977653595804342785695909132053340807625758460397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (604176545267808732025 : Int) * (133178142204897877611967276618162585838343883279 : Int) * (307074405579850025488603977653595804342785695909132053340807625758460397 : Int) = (80463109862540151170770078188095346676979088120051588061863589309975 : Int) * 329861630508716042486649 * 930918837411543375458162215689376825246381132053 := rfl
  have hBridge23 : ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH3) = N3.frac (80463109862540151170770078188095346676979088120051588061863589309975) (307074405579850025488603977653595804342785695909132053340807625758460397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307074405579850025488603977653595804342785695909132053340807625758460397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1535372027899250127443019888267979021713928479545660266704038128792301985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307074405579850025488603977653595804342785695909132053340807625758460397 + (80463109862540151170770078188095346676979088120051588061863589309975 : Int) * 5) * (1535372027899250127443019888267979021713928479545660266704038128792301985 : Int) = (307476721129162726244457828044536281076170591349732311281116943705010272 : Int) * 5 * 307074405579850025488603977653595804342785695909132053340807625758460397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH3)) = N3.frac (307476721129162726244457828044536281076170591349732311281116943705010272) (1535372027899250127443019888267979021713928479545660266704038128792301985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1535372027899250127443019888267979021713928479545660266704038128792301985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1535372027899250127443019888267979021713928479545660266704038128792301985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307476721129162726244457828044536281076170591349732311281116943705010272 : Int) * 1535372027899250127443019888267979021713928479545660266704038128792301985 = (307476721129162726244457828044536281076170591349732311281116943705010272 : Int) * 1535372027899250127443019888267979021713928479545660266704038128792301985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH3)) = q11EdgeS001G000082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 2 3 q11EdgeS001G000082F03LogH3 q11EdgeS001G000082F03LogH2 q11EdgeS001G000082F03LogH3_exact hBridge32
theorem q11EdgeS001G000082F03LogH1_exact : hsum (q11EdgeS001G000082F03LogY ^ 2) 1 5 = q11EdgeS001G000082F03LogH1 := by
  have hBridge1 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt2 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge6 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge8 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F03LogH1 = N3.frac (33801175415312451836677568195211932513197891864436523302259102836635027537595510950422673318711) (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F03LogH2 = N3.frac (307476721129162726244457828044536281076170591349732311281116943705010272) (1535372027899250127443019888267979021713928479545660266704038128792301985) := rfl
  have hInt19 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1535372027899250127443019888267979021713928479545660266704038128792301985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (604176545267808732025 : Int) * (307476721129162726244457828044536281076170591349732311281116943705010272 : Int) * (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 : Int) = (37154044624418197099592590382314495507988475275281280603331200479204227469170469316784072160 : Int) * 329861630508716042486649 * 1535372027899250127443019888267979021713928479545660266704038128792301985 := rfl
  have hBridge23 : ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH2) = N3.frac (37154044624418197099592590382314495507988475275281280603331200479204227469170469316784072160) (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 + (37154044624418197099592590382314495507988475275281280603331200479204227469170469316784072160 : Int) * 3) * (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 : Int) = (33801175415312451836677568195211932513197891864436523302259102836635027537595510950422673318711 : Int) * 3 * 101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH2)) = N3.frac (33801175415312451836677568195211932513197891864436523302259102836635027537595510950422673318711) (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33801175415312451836677568195211932513197891864436523302259102836635027537595510950422673318711 : Int) * 101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 = (33801175415312451836677568195211932513197891864436523302259102836635027537595510950422673318711 : Int) * 101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH2)) = q11EdgeS001G000082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 1 4 q11EdgeS001G000082F03LogH2 q11EdgeS001G000082F03LogH1 q11EdgeS001G000082F03LogH2_exact hBridge32
theorem q11EdgeS001G000082F03LogH0_exact : hsum (q11EdgeS001G000082F03LogY ^ 2) 0 6 = q11EdgeS001G000082F03LogH0 := by
  have hBridge1 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt2 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge6 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge8 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F03LogH0 = N3.frac (33432787302987279651106338400993530095818783181341670386844092702851890765116590573581016059887393096559250092877812572) (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F03LogH1 = N3.frac (33801175415312451836677568195211932513197891864436523302259102836635027537595510950422673318711) (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653) := rfl
  have hInt19 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (604176545267808732025 : Int) * (33801175415312451836677568195211932513197891864436523302259102836635027537595510950422673318711 : Int) * (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 : Int) = (20421877388414667175092187926759532855717244530448266018688703943315226512337620856080448860327194612789791617419775 : Int) * 329861630508716042486649 * 101292064112064100918733926814488854053069710167483726064967314908467469930379021443317667739653 := rfl
  have hBridge23 : ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH1) = N3.frac (20421877388414667175092187926759532855717244530448266018688703943315226512337620856080448860327194612789791617419775) (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 + (20421877388414667175092187926759532855717244530448266018688703943315226512337620856080448860327194612789791617419775 : Int) * 1) * (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 : Int) = (33432787302987279651106338400993530095818783181341670386844092702851890765116590573581016059887393096559250092877812572 : Int) * 1 * 33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH1)) = N3.frac (33432787302987279651106338400993530095818783181341670386844092702851890765116590573581016059887393096559250092877812572) (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33432787302987279651106338400993530095818783181341670386844092702851890765116590573581016059887393096559250092877812572 : Int) * 33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 = (33432787302987279651106338400993530095818783181341670386844092702851890765116590573581016059887393096559250092877812572 : Int) * 33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F03LogY ^ 2) * q11EdgeS001G000082F03LogH1)) = q11EdgeS001G000082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 0 5 q11EdgeS001G000082F03LogH1 q11EdgeS001G000082F03LogH0 q11EdgeS001G000082F03LogH1_exact hBridge32
theorem q11EdgeS001G000082F03LogP0_exact : (q11EdgeS001G000082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F03LogP0 := by
  have hBridge1 : q11EdgeS001G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082F03LogP1_exact : (q11EdgeS001G000082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F03LogP1 := by
  have hBridge1 : q11EdgeS001G000082F03LogP1 = N3.frac (604176545267808732025) (329861630508716042486649) := rfl
  have hBridge2 : q11EdgeS001G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt4 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge8 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge10 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (604176545267808732025 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 1 * 329861630508716042486649 := rfl
  have hBridge15 : (q11EdgeS001G000082F03LogP0 * (q11EdgeS001G000082F03LogY ^ 2)) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (604176545267808732025 : Int) * 329861630508716042486649 = (604176545267808732025 : Int) * 329861630508716042486649 := rfl
  have hBridge19 : (q11EdgeS001G000082F03LogP0 * (q11EdgeS001G000082F03LogY ^ 2)) = q11EdgeS001G000082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 0 q11EdgeS001G000082F03LogP0 q11EdgeS001G000082F03LogP1 q11EdgeS001G000082F03LogP0_exact hBridge19
theorem q11EdgeS001G000082F03LogP2_exact : (q11EdgeS001G000082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F03LogP2 := by
  have hBridge1 : q11EdgeS001G000082F03LogP2 = N3.frac (365029297851744533943112224198838260600625) (108808695281868706222382596639018070483343249201) := rfl
  have hBridge2 : q11EdgeS001G000082F03LogP1 = N3.frac (604176545267808732025) (329861630508716042486649) := rfl
  have hBridge3 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt4 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge8 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge10 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge9.trans hBridge8
  have hInt11 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108808695281868706222382596639018070483343249201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604176545267808732025 : Int) * (604176545267808732025 : Int) * (108808695281868706222382596639018070483343249201 : Int) = (365029297851744533943112224198838260600625 : Int) * 329861630508716042486649 * 329861630508716042486649 := rfl
  have hBridge15 : (q11EdgeS001G000082F03LogP1 * (q11EdgeS001G000082F03LogY ^ 2)) = N3.frac (365029297851744533943112224198838260600625) (108808695281868706222382596639018070483343249201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108808695281868706222382596639018070483343249201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108808695281868706222382596639018070483343249201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365029297851744533943112224198838260600625 : Int) * 108808695281868706222382596639018070483343249201 = (365029297851744533943112224198838260600625 : Int) * 108808695281868706222382596639018070483343249201 := rfl
  have hBridge19 : (q11EdgeS001G000082F03LogP1 * (q11EdgeS001G000082F03LogY ^ 2)) = q11EdgeS001G000082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 1 q11EdgeS001G000082F03LogP1 q11EdgeS001G000082F03LogP2 q11EdgeS001G000082F03LogP1_exact hBridge19
theorem q11EdgeS001G000082F03LogP3_exact : (q11EdgeS001G000082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F03LogP3 := by
  have hBridge1 : q11EdgeS001G000082F03LogP3 = N3.frac (220542140097600968150036530233248951548463633390134896172515625) (35891813639203249732434231154316392715390535885482967273600891322417449) := rfl
  have hBridge2 : q11EdgeS001G000082F03LogP2 = N3.frac (365029297851744533943112224198838260600625) (108808695281868706222382596639018070483343249201) := rfl
  have hBridge3 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt4 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge8 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge10 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge9.trans hBridge8
  have hInt11 : (108808695281868706222382596639018070483343249201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35891813639203249732434231154316392715390535885482967273600891322417449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (365029297851744533943112224198838260600625 : Int) * (604176545267808732025 : Int) * (35891813639203249732434231154316392715390535885482967273600891322417449 : Int) = (220542140097600968150036530233248951548463633390134896172515625 : Int) * 108808695281868706222382596639018070483343249201 * 329861630508716042486649 := rfl
  have hBridge15 : (q11EdgeS001G000082F03LogP2 * (q11EdgeS001G000082F03LogY ^ 2)) = N3.frac (220542140097600968150036530233248951548463633390134896172515625) (35891813639203249732434231154316392715390535885482967273600891322417449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35891813639203249732434231154316392715390535885482967273600891322417449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35891813639203249732434231154316392715390535885482967273600891322417449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220542140097600968150036530233248951548463633390134896172515625 : Int) * 35891813639203249732434231154316392715390535885482967273600891322417449 = (220542140097600968150036530233248951548463633390134896172515625 : Int) * 35891813639203249732434231154316392715390535885482967273600891322417449 := rfl
  have hBridge19 : (q11EdgeS001G000082F03LogP2 * (q11EdgeS001G000082F03LogY ^ 2)) = q11EdgeS001G000082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 2 q11EdgeS001G000082F03LogP2 q11EdgeS001G000082F03LogP3 q11EdgeS001G000082F03LogP2_exact hBridge19
theorem q11EdgeS001G000082F03LogP4_exact : (q11EdgeS001G000082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F03LogP4 := by
  have hBridge1 : q11EdgeS001G000082F03LogP4 = N3.frac (133246388290137626623162537484786088790620137290153044648480692958682060185750390625) (11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401) := rfl
  have hBridge2 : q11EdgeS001G000082F03LogP3 = N3.frac (220542140097600968150036530233248951548463633390134896172515625) (35891813639203249732434231154316392715390535885482967273600891322417449) := rfl
  have hBridge3 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt4 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge8 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge10 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge9.trans hBridge8
  have hInt11 : (35891813639203249732434231154316392715390535885482967273600891322417449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (220542140097600968150036530233248951548463633390134896172515625 : Int) * (604176545267808732025 : Int) * (11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401 : Int) = (133246388290137626623162537484786088790620137290153044648480692958682060185750390625 : Int) * 35891813639203249732434231154316392715390535885482967273600891322417449 * 329861630508716042486649 := rfl
  have hBridge15 : (q11EdgeS001G000082F03LogP3 * (q11EdgeS001G000082F03LogY ^ 2)) = N3.frac (133246388290137626623162537484786088790620137290153044648480692958682060185750390625) (11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133246388290137626623162537484786088790620137290153044648480692958682060185750390625 : Int) * 11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401 = (133246388290137626623162537484786088790620137290153044648480692958682060185750390625 : Int) * 11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401 := rfl
  have hBridge19 : (q11EdgeS001G000082F03LogP3 * (q11EdgeS001G000082F03LogY ^ 2)) = q11EdgeS001G000082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 3 q11EdgeS001G000082F03LogP3 q11EdgeS001G000082F03LogP4 q11EdgeS001G000082F03LogP3_exact hBridge19
theorem q11EdgeS001G000082F03LogP5_exact : (q11EdgeS001G000082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F03LogP5 := by
  have hBridge1 : q11EdgeS001G000082F03LogP5 = N3.frac (80504342546548355122574924469683090848862198122765373718057110976485181100466717493673438711429697265625) (3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249) := rfl
  have hBridge2 : q11EdgeS001G000082F03LogP4 = N3.frac (133246388290137626623162537484786088790620137290153044648480692958682060185750390625) (11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401) := rfl
  have hBridge3 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt4 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge8 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge10 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge9.trans hBridge8
  have hInt11 : (11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133246388290137626623162537484786088790620137290153044648480692958682060185750390625 : Int) * (604176545267808732025 : Int) * (3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249 : Int) = (80504342546548355122574924469683090848862198122765373718057110976485181100466717493673438711429697265625 : Int) * 11839332168942557250241627809485710213995160928666929020580595249041652329524820688179987138401 * 329861630508716042486649 := rfl
  have hBridge15 : (q11EdgeS001G000082F03LogP4 * (q11EdgeS001G000082F03LogY ^ 2)) = N3.frac (80504342546548355122574924469683090848862198122765373718057110976485181100466717493673438711429697265625) (3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80504342546548355122574924469683090848862198122765373718057110976485181100466717493673438711429697265625 : Int) * 3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249 = (80504342546548355122574924469683090848862198122765373718057110976485181100466717493673438711429697265625 : Int) * 3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249 := rfl
  have hBridge19 : (q11EdgeS001G000082F03LogP4 * (q11EdgeS001G000082F03LogY ^ 2)) = q11EdgeS001G000082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 4 q11EdgeS001G000082F03LogP4 q11EdgeS001G000082F03LogP5 q11EdgeS001G000082F03LogP4_exact hBridge19
theorem q11EdgeS001G000082F03LogP6_exact : (q11EdgeS001G000082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F03LogP6 := by
  have hBridge1 : q11EdgeS001G000082F03LogP6 = N3.frac (48638835558829852773287743895455291049272654156734535531821679444462527698126485204537163306635416085070796865261640869140625) (1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601) := rfl
  have hBridge2 : q11EdgeS001G000082F03LogP5 = N3.frac (80504342546548355122574924469683090848862198122765373718057110976485181100466717493673438711429697265625) (3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249) := rfl
  have hBridge3 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hInt4 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge8 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge10 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge9.trans hBridge8
  have hInt11 : (3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80504342546548355122574924469683090848862198122765373718057110976485181100466717493673438711429697265625 : Int) * (604176545267808732025 : Int) * (1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601 : Int) = (48638835558829852773287743895455291049272654156734535531821679444462527698126485204537163306635416085070796865261640869140625 : Int) * 3905341413381685517602353453475336819047631083523389598538034233638664673343354241227589876613553157370365489757708249 * 329861630508716042486649 := rfl
  have hBridge15 : (q11EdgeS001G000082F03LogP5 * (q11EdgeS001G000082F03LogY ^ 2)) = N3.frac (48638835558829852773287743895455291049272654156734535531821679444462527698126485204537163306635416085070796865261640869140625) (1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48638835558829852773287743895455291049272654156734535531821679444462527698126485204537163306635416085070796865261640869140625 : Int) * 1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601 = (48638835558829852773287743895455291049272654156734535531821679444462527698126485204537163306635416085070796865261640869140625 : Int) * 1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601 := rfl
  have hBridge19 : (q11EdgeS001G000082F03LogP5 * (q11EdgeS001G000082F03LogY ^ 2)) = q11EdgeS001G000082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03LogY ^ 2) 5 q11EdgeS001G000082F03LogP5 q11EdgeS001G000082F03LogP6 q11EdgeS001G000082F03LogP5_exact hBridge19
def q11EdgeS001G000082F03LogPositive : QI := ⟨((976196657513 : Rat) / 274877906944), ((1952393315027 : Rat) / 549755813888)⟩
theorem q11EdgeS001G000082F03LogPositive_exact : logPos q11EdgeS001G000082F03LogArgument q11EdgeS001G000082F03LogK = q11EdgeS001G000082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082F03LogArgument q11EdgeS001G000082F03LogK q11EdgeS001G000082F03LogDown q11EdgeS001G000082F03LogUp q11EdgeS001G000082F03LogY q11EdgeS001G000082F03LogH0 q11EdgeS001G000082F03LogP6 q11EdgeS001G000082F03LogPositive
    q11EdgeS001G000082F03LogDown_exact q11EdgeS001G000082F03LogUp_exact q11EdgeS001G000082F03LogY_exact q11EdgeS001G000082F03LogH0_exact q11EdgeS001G000082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F03LogDown = N3.frac (299457909899) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G000082F03LogUp = N3.frac (1197831639597) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082F03LogY = N3.frac (24580002955) (574335816843) := rfl
  have hBridge7 : q11EdgeS001G000082F03LogH0 = N3.frac (33432787302987279651106338400993530095818783181341670386844092702851890765116590573581016059887393096559250092877812572) (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797) := rfl
  have hBridge8 : q11EdgeS001G000082F03LogP6 = N3.frac (48638835558829852773287743895455291049272654156734535531821679444462527698126485204537163306635416085070796865261640869140625) (1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (299457909899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299457909898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (574335816843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574335816842 rfl
  have hInt15 : (0 : Int) * 574335816843 ≤ (24580002955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24580002955 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G000082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24580002955 : Int) * (33432787302987279651106338400993530095818783181341670386844092702851890765116590573581016059887393096559250092877812572 : Int) * (19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 : Int) = (821778010701313814151605166915650944691107123741882558973263791760393411933903007218146519683934579280672967615520657473696150260 : Int) * 574335816843 * 33412365425598864983931246213066770562963065936811222120825403998908575538604252952724935611027065901946460301260392797 := rfl
  have hBridge21 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0) = N3.frac (821778010701313814151605166915650944691107123741882558973263791760393411933903007218146519683934579280672967615520657473696150260) (19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (821778010701313814151605166915650944691107123741882558973263791760393411933903007218146519683934579280672967615520657473696150260 : Int) * (19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 : Int) = (1643556021402627628303210333831301889382214247483765117946527583520786823867806014436293039367869158561345935231041314947392300520 : Int) * 1 * 19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) = N3.frac (1643556021402627628303210333831301889382214247483765117946527583520786823867806014436293039367869158561345935231041314947392300520) (19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (739872199083955449836553305260711560664433201533713675858269133179038705366678698218654434375924029997445829136324025851109216412977442039928169877203643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24580002955 : Int) * (48638835558829852773287743895455291049272654156734535531821679444462527698126485204537163306635416085070796865261640869140625 : Int) * (739872199083955449836553305260711560664433201533713675858269133179038705366678698218654434375924029997445829136324025851109216412977442039928169877203643 : Int) = (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875 : Int) * 574335816843 * 1288222286311296425358453387283678222122738833832791718037702379461662546708556952233222598890328265951115785785390438603649744647129419667601 := rfl
  have hBridge31 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) = N3.frac (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875) (739872199083955449836553305260711560664433201533713675858269133179038705366678698218654434375924029997445829136324025851109216412977442039928169877203643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (574335816843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24580002955 : Int) * (24580002955 : Int) * (329861630508716042486649 : Int) = (604176545267808732025 : Int) * 574335816843 * 574335816843 := rfl
  have hBridge36 : (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) = N3.frac (604176545267808732025) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G000082F03LogY ^ 2) = (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogY) := pow_two q11EdgeS001G000082F03LogY
  have hBridge38 : (q11EdgeS001G000082F03LogY ^ 2) = N3.frac (604176545267808732025) (329861630508716042486649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 329861630508716042486649 - (604176545267808732025 : Int) * 1) * (329861630508716042486649 : Int) = (329257453963448233754624 : Int) * 1 * 329861630508716042486649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2)) = N3.frac (329257453963448233754624) (329861630508716042486649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (739872199083955449836553305260711560664433201533713675858269133179038705366678698218654434375924029997445829136324025851109216412977442039928169877203643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (329861630508716042486649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (738517044716674684755049820197759602618987422811990302199634519435907552202874147688967089677779476843911134808882995623135507426907173576405162517331968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (329257453963448233754624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875 : Int) * 329861630508716042486649 * (738517044716674684755049820197759602618987422811990302199634519435907552202874147688967089677779476843911134808882995623135507426907173576405162517331968 : Int) = (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875 : Int) * 739872199083955449836553305260711560664433201533713675858269133179038705366678698218654434375924029997445829136324025851109216412977442039928169877203643 * (329257453963448233754624 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))) = N3.frac (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875) (738517044716674684755049820197759602618987422811990302199634519435907552202874147688967089677779476843911134808882995623135507426907173576405162517331968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (738517044716674684755049820197759602618987422811990302199634519435907552202874147688967089677779476843911134808882995623135507426907173576405162517331968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (369258522358337342377524910098879801309493711405995151099817259717953776101437073844483544838889738421955567404441497811567753713453586788202581258665984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875 : Int) * (369258522358337342377524910098879801309493711405995151099817259717953776101437073844483544838889738421955567404441497811567753713453586788202581258665984 : Int) = (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875 : Int) * 1 * 738517044716674684755049820197759602618987422811990302199634519435907552202874147688967089677779476843911134808882995623135507426907173576405162517331968 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2)))) = N3.frac (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875) (369258522358337342377524910098879801309493711405995151099817259717953776101437073844483544838889738421955567404441497811567753713453586788202581258665984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G000082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G000082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G000082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G000082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197831639597 : Int) * 274877906944 - (299457909899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G000082F03LogUp - q11EdgeS001G000082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197831639596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (299457909899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1197831639596 : Int) = (1 : Int) * 1099511627776 * (299457909899 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G000082F03LogUp - q11EdgeS001G000082F03LogDown) / q11EdgeS001G000082F03LogDown) = N3.frac (1) (1197831639596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (369258522358337342377524910098879801309493711405995151099817259717953776101437073844483544838889738421955567404441497811567753713453586788202581258665984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1643556021402627628303210333831301889382214247483765117946527583520786823867806014436293039367869158561345935231041314947392300520 : Int) * 369258522358337342377524910098879801309493711405995151099817259717953776101437073844483544838889738421955567404441497811567753713453586788202581258665984 - (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875 : Int) * 19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871) * (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 : Int) = (2435188819739957036291789933403129485553061840295310926422601763156929224945509195502503525814478896496267856177090818574821593772083190475819296052110785 : Int) * 19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 * 369258522358337342377524910098879801309493711405995151099817259717953776101437073844483544838889738421955567404441497811567753713453586788202581258665984 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))))) = N3.frac (2435188819739957036291789933403129485553061840295310926422601763156929224945509195502503525814478896496267856177090818574821593772083190475819296052110785) (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G000082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2435188819739957036291789933403129485553061840295310926422601763156929224945509195502503525814478896496267856177090818574821593772083190475819296052110785 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768) * (2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 : Int) = (9629834435734651905380851880272751038575714210899105652007616907028210372318395910970128036306664477684132844220829008360798917745924743111775227457456469743677896839153 : Int) * 28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))))) + ((q11EdgeS001G000082F03LogK : Rat) * L2.lo)) = N3.frac (9629834435734651905380851880272751038575714210899105652007616907028210372318395910970128036306664477684132844220829008360798917745924743111775227457456469743677896839153) (2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (369258522358337342377524910098879801309493711405995151099817259717953776101437073844483544838889738421955567404441497811567753713453586788202581258665984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1643556021402627628303210333831301889382214247483765117946527583520786823867806014436293039367869158561345935231041314947392300520 : Int) * 369258522358337342377524910098879801309493711405995151099817259717953776101437073844483544838889738421955567404441497811567753713453586788202581258665984 + (1195542721763796857509627690015574265061506889773227916522729377277951689206718354291287253484416098478694718332335869411625330810546875 : Int) * 19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871) * (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 : Int) = (2435188819739957220405369085027845542035726102693747745894662788234028369445833296307063663649105457354504892777169984293808216951807079866120240876329535 : Int) * 19189918189368135462999822363132654091379459437258142279453369247098635412441842299717070556853809212976012820776859559508028479871 * 369258522358337342377524910098879801309493711405995151099817259717953776101437073844483544838889738421955567404441497811567753713453586788202581258665984 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))))) = N3.frac (2435188819739957220405369085027845542035726102693747745894662788234028369445833296307063663649105457354504892777169984293808216951807079866120240876329535) (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197831639596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2435188819739957220405369085027845542035726102693747745894662788234028369445833296307063663649105457354504892777169984293808216951807079866120240876329535 : Int) * 1197831639596 + (1 : Int) * 28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768) * (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 : Int) = (2435188819763694200863809567922653173905523788098208493551707286314018898183743921518071236692736440805753039113323560776349653434848600939219212194388543 : Int) * 28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 * 1197831639596 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))))) + ((q11EdgeS001G000082F03LogUp - q11EdgeS001G000082F03LogDown) / q11EdgeS001G000082F03LogDown)) = N3.frac (2435188819763694200863809567922653173905523788098208493551707286314018898183743921518071236692736440805753039113323560776349653434848600939219212194388543) (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G000082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2435188819763694200863809567922653173905523788098208493551707286314018898183743921518071236692736440805753039113323560776349653434848600939219212194388543 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768) * (2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 : Int) = (9629834435736915657814074094554546880285595901705586659643998113736011981969166515199767081514385312200621048003788497371989423070619890351541682280183424100201219305487 : Int) * 28432906221591975363069418077613744700831015778261626634685928998282440759810654686025232952594509858490578690141995331490717035935926182691598756917280768 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))))) + ((q11EdgeS001G000082F03LogUp - q11EdgeS001G000082F03LogDown) / q11EdgeS001G000082F03LogDown)) + ((q11EdgeS001G000082F03LogK : Rat) * L2.hi)) = N3.frac (9629834435736915657814074094554546880285595901705586659643998113736011981969166515199767081514385312200621048003788497371989423070619890351541682280183424100201219305487) (2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904786630052 : Int) * 2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 ≤ (9629834435734651905380851880272751038575714210899105652007616907028210372318395910970128036306664477684132844220829008360798917745924743111775227457456469743677896839153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2436392518837996268930353405271498100925332953986521977901007480268788119840269541030729258795362793944131624579107283304449850514089534408880677660177838649320279113728 rfl
  have hInt114 : (9629834435734651905380851880272751038575714210899105652007616907028210372318395910970128036306664477684132844220829008360798917745924743111775227457456469743677896839153 : Int) * 1099511627776 < ((3904786630052 : Int)+1) * 2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275180721593977699868228488421829297454089784876624483079019622991484932357249254557309467305035256220146280898606810046028992787295027386506471856622161350679720886271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))))) + ((q11EdgeS001G000082F03LogK : Rat) * L2.lo))) = N3.frac (3904786630052) 1099511627776 := root129_rdn_cert (3904786630052 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904786630054 : Int)-1) * 2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 < (9629834435736915657814074094554546880285595901705586659643998113736011981969166515199767081514385312200621048003788497371989423070619890351541682280183424100201219305487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2213841401140059865832192194518223705558977131829562422271058202600253016944247846710277334908035596284042492460650379145527759776313072830772631875190767715967578406911 rfl
  have hInt118 : (9629834435736915657814074094554546880285595901705586659643998113736011981969166515199767081514385312200621048003788497371989423070619890351541682280183424100201219305487 : Int) * 1099511627776 ≤ (3904786630054 : Int) * 2711573240431973968798581893693327398379422738863146460980027103260273052197518795588038726100398050164277905477714093350478843301384561795387149516800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 497731839291914102966389699175103692820445607033584038708968900660020035253270948877761391192362453880235413017063714204951083525071488964614517641609232284032421593088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))))) + ((q11EdgeS001G000082F03LogUp - q11EdgeS001G000082F03LogDown) / q11EdgeS001G000082F03LogDown)) + ((q11EdgeS001G000082F03LogK : Rat) * L2.hi))) = N3.frac (3904786630054) 1099511627776 := root129_rup_cert (3904786630054 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G000082F03LogPositive.lo = N3.frac (976196657513) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G000082F03LogPositive.hi = N3.frac (1952393315027) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904786630052 : Int) * 274877906944 = (976196657513 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))))) + ((q11EdgeS001G000082F03LogK : Rat) * L2.lo))) = q11EdgeS001G000082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904786630054 : Int) * 549755813888 = (1952393315027 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F03LogY * q11EdgeS001G000082F03LogP6) / ((1 : Rat) - (q11EdgeS001G000082F03LogY ^ 2))))) + ((q11EdgeS001G000082F03LogUp - q11EdgeS001G000082F03LogDown) / q11EdgeS001G000082F03LogDown)) + ((q11EdgeS001G000082F03LogK : Rat) * L2.hi))) = q11EdgeS001G000082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G000082F03LogValue : QI := ⟨((976196657513 : Rat) / 274877906944), ((1952393315027 : Rat) / 549755813888)⟩
theorem q11EdgeS001G000082F03LogValue_exact : logI q11EdgeS001G000082F03LogArgument = q11EdgeS001G000082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082F03LogArgument q11EdgeS001G000082F03LogK q11EdgeS001G000082F03LogPositive q11EdgeS001G000082F03LogValue q11EdgeS001G000082F03LogK_exact q11EdgeS001G000082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F03LogArgument = N3.frac (54576315052232446846307624283191754321881481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (54576315052232446846307624283191754321881481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54576315052232446846307624283191754321881480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F03LogPositive.lo = N3.frac (976196657513) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G000082F03LogPositive.hi = N3.frac (1952393315027) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G000082F03LogValue.lo = N3.frac (976196657513) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G000082F03LogValue.hi = N3.frac (1952393315027) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (976196657513 : Int) * 274877906944 = (976196657513 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G000082F03LogPositive.lo = q11EdgeS001G000082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952393315027 : Int) * 549755813888 = (1952393315027 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G000082F03LogPositive.hi = q11EdgeS001G000082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082F03AtanMagnitude : Rat := ((2462347649546937059647 : Rat) / 29648921975000000000)
def q11EdgeS001G000082F03AtanReduced : Rat := ((29648921975000000000 : Rat) / 2462347649546937059647)
def q11EdgeS001G000082F03AtanRatio : Rat := ((29648921975000000000 : Rat) / 2462347649546937059647)
def q11EdgeS001G000082F03AtanDown : Rat := ((3309781873 : Rat) / 274877906944)
def q11EdgeS001G000082F03AtanUp : Rat := ((13239127493 : Rat) / 1099511627776)
def q11EdgeS001G000082F03AtanIndex : Nat := 0
theorem q11EdgeS001G000082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082F03AtanArgument = q11EdgeS001G000082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082F03AtanArgument = N3.frac (2462347649546937059647) (29648921975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt5 : (0 : Int) * 29648921975000000000 ≤ (2462347649546937059647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2462347649546937059647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082F03AtanMagnitude = N3.frac (2462347649546937059647) (29648921975000000000) := rfl
  have hInt8 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2462347649546937059647 : Int) * 29648921975000000000 = (2462347649546937059647 : Int) * 29648921975000000000 := rfl
  have hBridge11 : q11EdgeS001G000082F03AtanArgument = q11EdgeS001G000082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082F03AtanMagnitude = q11EdgeS001G000082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G000082F03AtanMagnitude = N3.frac (2462347649546937059647) (29648921975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt5 : (1 : Int) * 29648921975000000000 < (2462347649546937059647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2432698727571937059646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29648921975000000000 * (2462347649546937059647 : Int) = (29648921975000000000 : Int) * 1 * (2462347649546937059647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082F03AtanMagnitude) = N3.frac (29648921975000000000) (2462347649546937059647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082F03AtanReduced = N3.frac (29648921975000000000) (2462347649546937059647) := rfl
  have hInt14 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29648921975000000000 : Int) * 2462347649546937059647 = (29648921975000000000 : Int) * 2462347649546937059647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082F03AtanMagnitude) = q11EdgeS001G000082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082F03AtanIndex_exact : atIdx q11EdgeS001G000082F03AtanReduced = q11EdgeS001G000082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G000082F03AtanReduced = N3.frac (29648921975000000000) (2462347649546937059647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2462347649546937059647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2462347649546937059646 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29648921975000000000 : Int) * 8 < (1 : Int) * 2462347649546937059647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225156273746937059646 rfl
  have hBridge13 : q11EdgeS001G000082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082F03AtanIndex]
theorem q11EdgeS001G000082F03AtanRatio_exact : (q11EdgeS001G000082F03AtanReduced - (q11EdgeS001G000082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082F03AtanReduced * ((q11EdgeS001G000082F03AtanIndex : Rat) / 4)) = q11EdgeS001G000082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G000082F03AtanReduced = N3.frac (29648921975000000000) (2462347649546937059647) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29648921975000000000 : Int) * 1 - (0 : Int) * 2462347649546937059647) * (2462347649546937059647 : Int) = (29648921975000000000 : Int) * 2462347649546937059647 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082F03AtanReduced - ((q11EdgeS001G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (29648921975000000000) (2462347649546937059647) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29648921975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2462347649546937059647 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082F03AtanReduced * ((q11EdgeS001G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082F03AtanReduced * ((q11EdgeS001G000082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29648921975000000000 : Int) * 1 * (2462347649546937059647 : Int) = (29648921975000000000 : Int) * 2462347649546937059647 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F03AtanReduced - ((q11EdgeS001G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F03AtanReduced * ((q11EdgeS001G000082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29648921975000000000) (2462347649546937059647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082F03AtanRatio = N3.frac (29648921975000000000) (2462347649546937059647) := rfl
  have hInt35 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2462347649546937059647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29648921975000000000 : Int) * 2462347649546937059647 = (29648921975000000000 : Int) * 2462347649546937059647 := rfl
  have hBridge38 : ((q11EdgeS001G000082F03AtanReduced - ((q11EdgeS001G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F03AtanReduced * ((q11EdgeS001G000082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082F03AtanDown_exact : rdn q11EdgeS001G000082F03AtanRatio = q11EdgeS001G000082F03AtanDown := by
  have hBridge1 : q11EdgeS001G000082F03AtanRatio = N3.frac (29648921975000000000) (2462347649546937059647) := rfl
  have hInt2 : 0 < (2462347649546937059647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13239127492 : Int) * 2462347649546937059647 ≤ (29648921975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557431006833758484676 rfl
  have hInt4 : (29648921975000000000 : Int) * 1099511627776 < ((13239127492 : Int)+1) * 2462347649546937059647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1904916642713178574970 rfl
  have hBridge5 : (rdn q11EdgeS001G000082F03AtanRatio) = N3.frac (13239127492) 1099511627776 := root129_rdn_cert (13239127492 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13239127492 : Int) * 274877906944 = (3309781873 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082F03AtanRatio) = q11EdgeS001G000082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082F03AtanUp_exact : rup q11EdgeS001G000082F03AtanRatio = q11EdgeS001G000082F03AtanUp := by
  have hBridge1 : q11EdgeS001G000082F03AtanRatio = N3.frac (29648921975000000000) (2462347649546937059647) := rfl
  have hInt2 : 0 < (2462347649546937059647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13239127493 : Int)-1) * 2462347649546937059647 < (29648921975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557431006833758484675 rfl
  have hInt4 : (29648921975000000000 : Int) * 1099511627776 ≤ (13239127493 : Int) * 2462347649546937059647 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1904916642713178574971 rfl
  have hBridge5 : (rup q11EdgeS001G000082F03AtanRatio) = N3.frac (13239127493) 1099511627776 := root129_rup_cert (13239127493 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F03AtanUp = N3.frac (13239127493) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13239127493 : Int) * 1099511627776 = (13239127493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082F03AtanRatio) = q11EdgeS001G000082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082F03AtanH0 : Rat := ((8532584621049900929938265775174275749959324714989885388700431700097683006975084338323704448055458531939803646241219493 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G000082F03AtanH1 : Rat := ((37641150485728261452547994174835785633136843564851941276525177916206190310528557313922193165243 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G000082F03AtanH2 : Rat := ((298900934820872950705740804715283170348791266512793901743637952193255653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G000082F03AtanH3 : Rat := ((565126360170369072243140302910910465251615849599 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G000082F03AtanH4 : Rat := ((831037909080636003117335 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G000082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F03AtanP1 : Rat := ((10954656046839388129 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G000082F03AtanP2 : Rat := ((120004489104554770601285528299106120641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G000082F03AtanP3 : Rat := ((1314607902217082387486588682227144225469299284463297270689 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G000082F03AtanP4 : Rat := ((14401077405245204647970685188745978921418464738359162584775238300908446250881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G000082F03AtanP5 : Rat := ((157758849678371466628172315249341006237134842745226891671588823816178769177608259175350067191649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G000082F03AtanP6 : Rat := ((1728193936571598047996915564316018949878095430504624952464582779524632171668697701184299053091648134379876538534721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G000082F03AtanH6_exact : hsum (-q11EdgeS001G000082F03AtanDown ^ 2) 6 0 = q11EdgeS001G000082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge8 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (-10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082F03AtanH5_exact : hsum (-q11EdgeS001G000082F03AtanDown ^ 2) 5 1 = q11EdgeS001G000082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge8 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (-10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10954656046839388129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH6)) = q11EdgeS001G000082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F03AtanDown ^ 2) 5 0 q11EdgeS001G000082F03AtanH6 q11EdgeS001G000082F03AtanH5 q11EdgeS001G000082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b2b5b62cbbe2ffb : q11EdgeS001G000082F03AtanH4 = N3.frac (831037909080636003117335) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanH4_exact : hsum (-q11EdgeS001G000082F03AtanDown ^ 2) 4 2 = q11EdgeS001G000082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge8 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (-10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F03AtanH4 = N3.frac (831037909080636003117335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b2b5b62cbbe2ffb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10954656046839388129 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-10954656046839388129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH5) = N3.frac (-10954656046839388129) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-10954656046839388129 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831037909080636003117335 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH5)) = N3.frac (831037909080636003117335) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831037909080636003117335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831037909080636003117335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH5)) = q11EdgeS001G000082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F03AtanDown ^ 2) 4 1 q11EdgeS001G000082F03AtanH5 q11EdgeS001G000082F03AtanH4 q11EdgeS001G000082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42989b52de5fad78 : q11EdgeS001G000082F03AtanH3 = N3.frac (565126360170369072243140302910910465251615849599) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanH3_exact : hsum (-q11EdgeS001G000082F03AtanDown ^ 2) 3 3 = q11EdgeS001G000082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge8 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (-10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F03AtanH3 = N3.frac (565126360170369072243140302910910465251615849599) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_42989b52de5fad78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F03AtanH4 = N3.frac (831037909080636003117335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b2b5b62cbbe2ffb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10954656046839388129 : Int) * (831037909080636003117335 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-9103734455862950848705855869944107993116215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH4) = N3.frac (-9103734455862950848705855869944107993116215) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-9103734455862950848705855869944107993116215 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565126360170369072243140302910910465251615849599 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH4)) = N3.frac (565126360170369072243140302910910465251615849599) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565126360170369072243140302910910465251615849599 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565126360170369072243140302910910465251615849599 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH4)) = q11EdgeS001G000082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F03AtanDown ^ 2) 3 2 q11EdgeS001G000082F03AtanH4 q11EdgeS001G000082F03AtanH3 q11EdgeS001G000082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_23a95d2c1605f30d : q11EdgeS001G000082F03AtanH2 = N3.frac (298900934820872950705740804715283170348791266512793901743637952193255653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanH2_exact : hsum (-q11EdgeS001G000082F03AtanDown ^ 2) 2 4 = q11EdgeS001G000082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge8 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (-10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F03AtanH2 = N3.frac (298900934820872950705740804715283170348791266512793901743637952193255653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_23a95d2c1605f30d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F03AtanH3 = N3.frac (565126360170369072243140302910910465251615849599) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_42989b52de5fad78
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10954656046839388129 : Int) * (565126360170369072243140302910910465251615849599 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-6190764898668667505411713918098912099478168867193185367775650010271 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH3) = N3.frac (-6190764898668667505411713918098912099478168867193185367775650010271) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-6190764898668667505411713918098912099478168867193185367775650010271 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298900934820872950705740804715283170348791266512793901743637952193255653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH3)) = N3.frac (298900934820872950705740804715283170348791266512793901743637952193255653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298900934820872950705740804715283170348791266512793901743637952193255653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298900934820872950705740804715283170348791266512793901743637952193255653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH3)) = q11EdgeS001G000082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F03AtanDown ^ 2) 2 3 q11EdgeS001G000082F03AtanH3 q11EdgeS001G000082F03AtanH2 q11EdgeS001G000082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06ace36c8c348ce0 : q11EdgeS001G000082F03AtanH1 = N3.frac (37641150485728261452547994174835785633136843564851941276525177916206190310528557313922193165243) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanH1_exact : hsum (-q11EdgeS001G000082F03AtanDown ^ 2) 1 5 = q11EdgeS001G000082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge8 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (-10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F03AtanH1 = N3.frac (37641150485728261452547994174835785633136843564851941276525177916206190310528557313922193165243) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_06ace36c8c348ce0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F03AtanH2 = N3.frac (298900934820872950705740804715283170348791266512793901743637952193255653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_23a95d2c1605f30d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10954656046839388129 : Int) * (298900934820872950705740804715283170348791266512793901743637952193255653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-3274356933041421692882146969522783094292350094560635230697587862776109097905016346990343237 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH2) = N3.frac (-3274356933041421692882146969522783094292350094560635230697587862776109097905016346990343237) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-3274356933041421692882146969522783094292350094560635230697587862776109097905016346990343237 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37641150485728261452547994174835785633136843564851941276525177916206190310528557313922193165243 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH2)) = N3.frac (37641150485728261452547994174835785633136843564851941276525177916206190310528557313922193165243) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37641150485728261452547994174835785633136843564851941276525177916206190310528557313922193165243 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37641150485728261452547994174835785633136843564851941276525177916206190310528557313922193165243 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH2)) = q11EdgeS001G000082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F03AtanDown ^ 2) 1 4 q11EdgeS001G000082F03AtanH2 q11EdgeS001G000082F03AtanH1 q11EdgeS001G000082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ad51da3780731e40 : q11EdgeS001G000082F03AtanH0 = N3.frac (8532584621049900929938265775174275749959324714989885388700431700097683006975084338323704448055458531939803646241219493) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanH0_exact : hsum (-q11EdgeS001G000082F03AtanDown ^ 2) 0 6 = q11EdgeS001G000082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge8 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (-10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F03AtanH0 = N3.frac (8532584621049900929938265775174275749959324714989885388700431700097683006975084338323704448055458531939803646241219493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ad51da3780731e40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F03AtanH1 = N3.frac (37641150485728261452547994174835785633136843564851941276525177916206190310528557313922193165243) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_06ace36c8c348ce0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10954656046839388129 : Int) * (37641150485728261452547994174835785633136843564851941276525177916206190310528557313922193165243 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-412345856778474470913846513075614703256320770287905327120590259281114164780334710697587768056011522381727909600347 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH1) = N3.frac (-412345856778474470913846513075614703256320770287905327120590259281114164780334710697587768056011522381727909600347) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-412345856778474470913846513075614703256320770287905327120590259281114164780334710697587768056011522381727909600347 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532584621049900929938265775174275749959324714989885388700431700097683006975084338323704448055458531939803646241219493 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH1)) = N3.frac (8532584621049900929938265775174275749959324714989885388700431700097683006975084338323704448055458531939803646241219493) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532584621049900929938265775174275749959324714989885388700431700097683006975084338323704448055458531939803646241219493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532584621049900929938265775174275749959324714989885388700431700097683006975084338323704448055458531939803646241219493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F03AtanDown ^ 2)) * q11EdgeS001G000082F03AtanH1)) = q11EdgeS001G000082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F03AtanDown ^ 2) 0 5 q11EdgeS001G000082F03AtanH1 q11EdgeS001G000082F03AtanH0 q11EdgeS001G000082F03AtanH1_exact hBridge33
theorem q11EdgeS001G000082F03AtanP0_exact : (q11EdgeS001G000082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c0c3b8b3fee2ac9 : q11EdgeS001G000082F03AtanP1 = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanP1_exact : (q11EdgeS001G000082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G000082F03AtanP1 = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c0c3b8b3fee2ac9
  have hBridge2 : q11EdgeS001G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge10 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10954656046839388129 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F03AtanP0 * (q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10954656046839388129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (10954656046839388129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F03AtanP0 * (q11EdgeS001G000082F03AtanDown ^ 2)) = q11EdgeS001G000082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03AtanDown ^ 2) 0 q11EdgeS001G000082F03AtanP0 q11EdgeS001G000082F03AtanP1 q11EdgeS001G000082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_603f07aba1bb7b2c : q11EdgeS001G000082F03AtanP2 = N3.frac (120004489104554770601285528299106120641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanP2_exact : (q11EdgeS001G000082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G000082F03AtanP2 = N3.frac (120004489104554770601285528299106120641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_603f07aba1bb7b2c
  have hBridge2 : q11EdgeS001G000082F03AtanP1 = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c0c3b8b3fee2ac9
  have hBridge3 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge10 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10954656046839388129 : Int) * (10954656046839388129 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (120004489104554770601285528299106120641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F03AtanP1 * (q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (120004489104554770601285528299106120641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120004489104554770601285528299106120641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (120004489104554770601285528299106120641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F03AtanP1 * (q11EdgeS001G000082F03AtanDown ^ 2)) = q11EdgeS001G000082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03AtanDown ^ 2) 1 q11EdgeS001G000082F03AtanP1 q11EdgeS001G000082F03AtanP2 q11EdgeS001G000082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52588888aacd9f8b : q11EdgeS001G000082F03AtanP3 = N3.frac (1314607902217082387486588682227144225469299284463297270689) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanP3_exact : (q11EdgeS001G000082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G000082F03AtanP3 = N3.frac (1314607902217082387486588682227144225469299284463297270689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_52588888aacd9f8b
  have hBridge2 : q11EdgeS001G000082F03AtanP2 = N3.frac (120004489104554770601285528299106120641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_603f07aba1bb7b2c
  have hBridge3 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge10 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120004489104554770601285528299106120641 : Int) * (10954656046839388129 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1314607902217082387486588682227144225469299284463297270689 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F03AtanP2 * (q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (1314607902217082387486588682227144225469299284463297270689) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1314607902217082387486588682227144225469299284463297270689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1314607902217082387486588682227144225469299284463297270689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F03AtanP2 * (q11EdgeS001G000082F03AtanDown ^ 2)) = q11EdgeS001G000082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03AtanDown ^ 2) 2 q11EdgeS001G000082F03AtanP2 q11EdgeS001G000082F03AtanP3 q11EdgeS001G000082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9ccbc52fcab387ad : q11EdgeS001G000082F03AtanP4 = N3.frac (14401077405245204647970685188745978921418464738359162584775238300908446250881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanP4_exact : (q11EdgeS001G000082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G000082F03AtanP4 = N3.frac (14401077405245204647970685188745978921418464738359162584775238300908446250881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9ccbc52fcab387ad
  have hBridge2 : q11EdgeS001G000082F03AtanP3 = N3.frac (1314607902217082387486588682227144225469299284463297270689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_52588888aacd9f8b
  have hBridge3 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge10 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1314607902217082387486588682227144225469299284463297270689 : Int) * (10954656046839388129 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (14401077405245204647970685188745978921418464738359162584775238300908446250881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F03AtanP3 * (q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (14401077405245204647970685188745978921418464738359162584775238300908446250881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14401077405245204647970685188745978921418464738359162584775238300908446250881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (14401077405245204647970685188745978921418464738359162584775238300908446250881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F03AtanP3 * (q11EdgeS001G000082F03AtanDown ^ 2)) = q11EdgeS001G000082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03AtanDown ^ 2) 3 q11EdgeS001G000082F03AtanP3 q11EdgeS001G000082F03AtanP4 q11EdgeS001G000082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_34ccb27977e50d10 : q11EdgeS001G000082F03AtanP5 = N3.frac (157758849678371466628172315249341006237134842745226891671588823816178769177608259175350067191649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanP5_exact : (q11EdgeS001G000082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G000082F03AtanP5 = N3.frac (157758849678371466628172315249341006237134842745226891671588823816178769177608259175350067191649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_34ccb27977e50d10
  have hBridge2 : q11EdgeS001G000082F03AtanP4 = N3.frac (14401077405245204647970685188745978921418464738359162584775238300908446250881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9ccbc52fcab387ad
  have hBridge3 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge10 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14401077405245204647970685188745978921418464738359162584775238300908446250881 : Int) * (10954656046839388129 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (157758849678371466628172315249341006237134842745226891671588823816178769177608259175350067191649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F03AtanP4 * (q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (157758849678371466628172315249341006237134842745226891671588823816178769177608259175350067191649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157758849678371466628172315249341006237134842745226891671588823816178769177608259175350067191649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (157758849678371466628172315249341006237134842745226891671588823816178769177608259175350067191649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F03AtanP4 * (q11EdgeS001G000082F03AtanDown ^ 2)) = q11EdgeS001G000082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03AtanDown ^ 2) 4 q11EdgeS001G000082F03AtanP4 q11EdgeS001G000082F03AtanP5 q11EdgeS001G000082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df486d178e292fc5 : q11EdgeS001G000082F03AtanP6 = N3.frac (1728193936571598047996915564316018949878095430504624952464582779524632171668697701184299053091648134379876538534721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanP6_exact : (q11EdgeS001G000082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G000082F03AtanP6 = N3.frac (1728193936571598047996915564316018949878095430504624952464582779524632171668697701184299053091648134379876538534721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_df486d178e292fc5
  have hBridge2 : q11EdgeS001G000082F03AtanP5 = N3.frac (157758849678371466628172315249341006237134842745226891671588823816178769177608259175350067191649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_34ccb27977e50d10
  have hBridge3 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3309781873 : Int) * (3309781873 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10954656046839388129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F03AtanDown ^ 2) = (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanDown) := pow_two q11EdgeS001G000082F03AtanDown
  have hBridge10 : (q11EdgeS001G000082F03AtanDown ^ 2) = N3.frac (10954656046839388129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157758849678371466628172315249341006237134842745226891671588823816178769177608259175350067191649 : Int) * (10954656046839388129 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1728193936571598047996915564316018949878095430504624952464582779524632171668697701184299053091648134379876538534721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F03AtanP5 * (q11EdgeS001G000082F03AtanDown ^ 2)) = N3.frac (1728193936571598047996915564316018949878095430504624952464582779524632171668697701184299053091648134379876538534721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1728193936571598047996915564316018949878095430504624952464582779524632171668697701184299053091648134379876538534721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1728193936571598047996915564316018949878095430504624952464582779524632171668697701184299053091648134379876538534721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F03AtanP5 * (q11EdgeS001G000082F03AtanDown ^ 2)) = q11EdgeS001G000082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F03AtanDown ^ 2) 5 q11EdgeS001G000082F03AtanP5 q11EdgeS001G000082F03AtanP6 q11EdgeS001G000082F03AtanP5_exact hBridge19
def q11EdgeS001G000082F03AtanSeries : QI := ⟨((27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Rat) / (45045 * 2 ^ 494)), ((27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G000082F03AtanShifted : QI := ⟨((27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Rat) / (45045 * 2 ^ 494)), ((27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G000082F03AtanPositive : QI := ⟨((68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563 : Rat) / (859165191650390625 * 2 ^ 494)), ((68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G000082F03AtanValue : QI := ⟨((1713870338449 : Rat) / 1099511627776), ((1713870338451 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d491c111765ea670 : q11EdgeS001G000082F03AtanSeries.lo = N3.frac (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34537b410cf2566f : q11EdgeS001G000082F03AtanSeries.hi = N3.frac (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanSeries_exact : atser q11EdgeS001G000082F03AtanRatio = q11EdgeS001G000082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082F03AtanRatio q11EdgeS001G000082F03AtanDown q11EdgeS001G000082F03AtanUp q11EdgeS001G000082F03AtanH0 q11EdgeS001G000082F03AtanP6 q11EdgeS001G000082F03AtanSeries
    q11EdgeS001G000082F03AtanDown_exact q11EdgeS001G000082F03AtanUp_exact q11EdgeS001G000082F03AtanH0_exact q11EdgeS001G000082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F03AtanDown = N3.frac (3309781873) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G000082F03AtanUp = N3.frac (13239127493) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082F03AtanH0 = N3.frac (8532584621049900929938265775174275749959324714989885388700431700097683006975084338323704448055458531939803646241219493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ad51da3780731e40
  have hBridge7 : q11EdgeS001G000082F03AtanP6 = N3.frac (1728193936571598047996915564316018949878095430504624952464582779524632171668697701184299053091648134379876538534721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_df486d178e292fc5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3309781873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3309781873 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3309781873 : Int) * (8532584621049900929938265775174275749959324714989885388700431700097683006975084338323704448055458531939803646241219493 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (28240993908589536326355515071728111293118853428994414037868247868257883545786266705629996188383426747717553635508492863345650389 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanH0) = N3.frac (28240993908589536326355515071728111293118853428994414037868247868257883545786266705629996188383426747717553635508492863345650389) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3309781873 : Int) * (1728193936571598047996915564316018949878095430504624952464582779524632171668697701184299053091648134379876538534721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5719944964293186985902375094684725163831015815648338910330762758178583118781679812896563638133801602864783463220205546912433 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanP6) = N3.frac (5719944964293186985902375094684725163831015815648338910330762758178583118781679812896563638133801602864783463220205546912433) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5719944964293186985902375094684725163831015815648338910330762758178583118781679812896563638133801602864783463220205546912433 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5719944964293186985902375094684725163831015815648338910330762758178583118781679812896563638133801602864783463220205546912433 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanP6) / (13 : Rat)) = N3.frac (5719944964293186985902375094684725163831015815648338910330762758178583118781679812896563638133801602864783463220205546912433) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((28240993908589536326355515071728111293118853428994414037868247868257883545786266705629996188383426747717553635508492863345650389 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5719944964293186985902375094684725163831015815648338910330762758178583118781679812896563638133801602864783463220205546912433 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanH0) - ((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanP6) / (13 : Rat))) = N3.frac (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((28240993908589536326355515071728111293118853428994414037868247868257883545786266705629996188383426747717553635508492863345650389 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5719944964293186985902375094684725163831015815648338910330762758178583118781679812896563638133801602864783463220205546912433 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (27739779199984601032634119493013293576048855051814414315039370215353894075147761474235217127891321019970378997571564488269334721907064013671454241351097 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanH0) + ((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanP6) / (13 : Rat))) = N3.frac (27739779199984601032634119493013293576048855051814414315039370215353894075147761474235217127891321019970378997571564488269334721907064013671454241351097) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13239127493 : Int) * 274877906944 - (3309781873 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G000082F03AtanUp - q11EdgeS001G000082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((27739779199984601032634119493013293576048855051814414315039370215353894075147761474235217127891321019970378997571564488269334721907064013671454241351097 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanH0) + ((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F03AtanUp - q11EdgeS001G000082F03AtanDown)) = N3.frac (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082F03AtanSeries.lo = N3.frac (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d491c111765ea670
  have hBridge52 : q11EdgeS001G000082F03AtanSeries.hi = N3.frac (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34537b410cf2566f
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanH0) - ((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanP6) / (13 : Rat))) = q11EdgeS001G000082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanH0) + ((q11EdgeS001G000082F03AtanDown * q11EdgeS001G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F03AtanUp - q11EdgeS001G000082F03AtanDown)) = q11EdgeS001G000082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2ca5186213b07f80 : q11EdgeS001G000082F03AtanShifted.lo = N3.frac (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_448c1ea83ab9175a : q11EdgeS001G000082F03AtanShifted.hi = N3.frac (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanShifted_exact : atanS q11EdgeS001G000082F03AtanReduced = q11EdgeS001G000082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082F03AtanReduced q11EdgeS001G000082F03AtanRatio q11EdgeS001G000082F03AtanIndex q11EdgeS001G000082F03AtanSeries q11EdgeS001G000082F03AtanShifted
    q11EdgeS001G000082F03AtanIndex_exact q11EdgeS001G000082F03AtanRatio_exact q11EdgeS001G000082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F03AtanSeries.lo = N3.frac (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d491c111765ea670
  have hBridge5 : q11EdgeS001G000082F03AtanSeries.hi = N3.frac (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34537b410cf2566f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082F03AtanSeries.lo) = N3.frac (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082F03AtanSeries.hi) = N3.frac (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082F03AtanShifted.lo = N3.frac (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2ca5186213b07f80
  have hBridge17 : q11EdgeS001G000082F03AtanShifted.hi = N3.frac (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_448c1ea83ab9175a
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082F03AtanSeries.lo) = q11EdgeS001G000082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082F03AtanSeries.hi) = q11EdgeS001G000082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_57ae50822f233a03 : q11EdgeS001G000082F03AtanPositive.lo = N3.frac (68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b54d295905158699 : q11EdgeS001G000082F03AtanPositive.hi = N3.frac (68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F03AtanPositive_exact : atanP q11EdgeS001G000082F03AtanMagnitude = q11EdgeS001G000082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082F03AtanMagnitude q11EdgeS001G000082F03AtanReduced q11EdgeS001G000082F03AtanShifted q11EdgeS001G000082F03AtanPositive
    q11EdgeS001G000082F03AtanReduced_exact q11EdgeS001G000082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F03AtanMagnitude = N3.frac (2462347649546937059647) (29648921975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt7 : (1 : Int) * 29648921975000000000 < (2462347649546937059647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2432698727571937059646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082F03AtanShifted.lo = N3.frac (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2ca5186213b07f80
  have hBridge24 : q11EdgeS001G000082F03AtanShifted.hi = N3.frac (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_448c1ea83ab9175a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (27739779202079989854131438685640128195333025563811839920937625704978196540561642865151569733089930676252073705455375546557607360948092246014554860840377 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F03AtanShifted.hi) = N3.frac (68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (27739779199984601032634079853794691024263042748355008149893984866414291632159112882049302950310307862929275624385552221024226868957663897647014138190407 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F03AtanShifted.lo) = N3.frac (68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082F03AtanPositive.lo = N3.frac (68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57ae50822f233a03
  have hBridge46 : q11EdgeS001G000082F03AtanPositive.hi = N3.frac (68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b54d295905158699
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F03AtanShifted.hi) = q11EdgeS001G000082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F03AtanShifted.lo) = q11EdgeS001G000082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082F03AtanValue_exact : atanI q11EdgeS001G000082F03AtanArgument = q11EdgeS001G000082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082F03AtanArgument q11EdgeS001G000082F03AtanMagnitude q11EdgeS001G000082F03AtanPositive q11EdgeS001G000082F03AtanValue
    q11EdgeS001G000082F03AtanMagnitude_exact q11EdgeS001G000082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F03AtanArgument = N3.frac (2462347649546937059647) (29648921975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt7 : (0 : Int) * 29648921975000000000 ≤ (2462347649546937059647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2462347649546937059647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F03AtanPositive.lo = N3.frac (68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57ae50822f233a03
  have hBridge10 : q11EdgeS001G000082F03AtanPositive.hi = N3.frac (68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b54d295905158699
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713870338449 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10715688402596608998732006836402408191629104784665761980019480739098166759608310704788998390740068759628173262606621827158101662190123267999410891931384978296052645888 rfl
  have hInt13 : (68497176145217373951990984142653052915571038276921304411869590050461163211837730223749983016872739181395362479337867173291029120533657983042629423347820434997930883563 : Int) * 1099511627776 < ((1713870338449 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33227800175210850395825507918607959384135146257941620985746370900378355107621796282185747988164617440651328022507053587943602732957858235632414413668615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G000082F03AtanPositive.lo) = N3.frac (1713870338449) 1099511627776 := root129_rdn_cert (1713870338449 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713870338451 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10715688644179323575103429163354389047547045890058727088447076044106600576585797892077936861906880076837359205501740088247610847681926840741537738026226466087675887615 rfl
  have hInt17 : (68497176145257340322249637415312091379289392844704550825459540319471271677196087718014227098963933181244992949534045864865496780996519381289088657959553727831031416341 : Int) * 1099511627776 ≤ (1713870338451 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33227799933628135819454085591655978528217205152548655877318775595369921290644309094896809516997806123442142079611935326854093547466054662890287567573773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G000082F03AtanPositive.hi) = N3.frac (1713870338451) 1099511627776 := root129_rup_cert (1713870338451 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082F03AtanValue.lo = N3.frac (1713870338449) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G000082F03AtanValue.hi = N3.frac (1713870338451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713870338449 : Int) * 1099511627776 = (1713870338449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082F03AtanPositive.lo) = q11EdgeS001G000082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713870338451 : Int) * 1099511627776 = (1713870338451 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082F03AtanPositive.hi) = q11EdgeS001G000082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082F03 : EV := ⟨⟨((5157194035731 : Rat) / 1099511627776), ((2578597017869 : Rat) / 549755813888)⟩, ⟨((976196657513 : Rat) / 549755813888), ((1952393315027 : Rat) / 1099511627776)⟩, ⟨((1713870338449 : Rat) / 1099511627776), ((1713870338451 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G000082F03AtU_exact : edge q11EdgeS001G000082F03U q11EdgeS001G000082Y = q11EdgeS001G000082F03 := by
  refine q11Edge082_exact q11EdgeS001G000082F03U q11EdgeS001G000082Y q11EdgeS001G000082F03LogArgument q11EdgeS001G000082F03AtanArgument q11EdgeS001G000082F03LogValue q11EdgeS001G000082F03AtanValue q11EdgeS001G000082F03
    q11EdgeS001G000082F03LogArgument_exact q11EdgeS001G000082F03AtanArgument_exact q11EdgeS001G000082F03LogValue_exact q11EdgeS001G000082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F03U = N3.frac (7387042948640811178941) (1251206922395609045000) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (1251206922395609045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251206922395609044999 rfl
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (7387042948640811178941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7387042948640811178941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082F03LogValue.lo = N3.frac (976196657513) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G000082F03LogValue.hi = N3.frac (1952393315027) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (976196657513 : Int) * (549755813888 : Int) = (976196657513 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.lo) = N3.frac (976196657513) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952393315027 : Int) * (1099511627776 : Int) = (1952393315027 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.hi) = N3.frac (1952393315027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082F03AtanValue.lo = N3.frac (1713870338449) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G000082F03AtanValue.hi = N3.frac (1713870338451) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((976196657513 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426440843625 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.lo) - (1 : Rat)) = N3.frac (426440843625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5502866239711181642011435335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7387042948640811178941 : Int) * (426440843625 : Int) * (5502866239711181642011435335680 : Int) = (25201094615299960530015446992809 : Int) * 1251206922395609045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.lo) - (1 : Rat))) = N3.frac (25201094615299960530015446992809) (5502866239711181642011435335680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (1713870338449 : Int) * (4299114249774360657821433856 : Int) = (476385074436949157969765625 : Int) * 250241384479121809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082F03AtanValue.lo) = N3.frac (476385074436949157969765625) (4299114249774360657821433856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5502866239711181642011435335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5502866239711181642011435335680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25201094615299960530015446992809 : Int) * 4299114249774360657821433856 + (476385074436949157969765625 : Int) * 5502866239711181642011435335680) * (5502866239711181642011435335680 : Int) = (25810867510579255452216746992809 : Int) * 5502866239711181642011435335680 * 4299114249774360657821433856 := rfl
  have hBridge57 : ((q11EdgeS001G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F03AtanValue.lo)) = N3.frac (25810867510579255452216746992809) (5502866239711181642011435335680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952393315027 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852881687251 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.hi) - (1 : Rat)) = N3.frac (852881687251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7387042948640811178941 : Int) * (852881687251 : Int) * (1375716559927795410502858833920000 : Int) = (6300273653832377175452502559381191 : Int) * 1251206922395609045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.hi) - (1 : Rat))) = N3.frac (6300273653832377175452502559381191) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (1713870338451 : Int) * (4299114249774360657821433856 : Int) = (476385074437505075256796875 : Int) * 250241384479121809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082F03AtanValue.hi) = N3.frac (476385074437505075256796875) (4299114249774360657821433856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6300273653832377175452502559381191 : Int) * 4299114249774360657821433856 + (476385074437505075256796875 : Int) * 1375716559927795410502858833920000) * (1375716559927795410502858833920000 : Int) = (6452716877652378799534677559381191 : Int) * 1375716559927795410502858833920000 * 4299114249774360657821433856 := rfl
  have hBridge77 : ((q11EdgeS001G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F03AtanValue.hi)) = N3.frac (6452716877652378799534677559381191) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5502866239711181642011435335680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5157194035731 : Int) * 5502866239711181642011435335680 ≤ (25810867510579255452216746992809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3688754713204978363498657480704 rfl
  have hInt80 : (25810867510579255452216746992809 : Int) * 1099511627776 < ((5157194035731 : Int)+1) * 5502866239711181642011435335680 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1814111526506203278512777854975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F03AtanValue.lo))) = N3.frac (5157194035731) 1099511627776 := root129_rdn_cert (5157194035731 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375716559927795410502858833920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5157194035738 : Int)-1) * 1375716559927795410502858833920000 < (6452716877652378799534677559381191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985624942420968394625587888521215 rfl
  have hInt84 : (6452716877652378799534677559381191 : Int) * 1099511627776 ≤ (5157194035738 : Int) * 1375716559927795410502858833920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390091617506827015877270945398784 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F03AtanValue.hi))) = N3.frac (5157194035738) 1099511627776 := root129_rup_cert (5157194035738 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082F03.g.lo = N3.frac (5157194035731) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5157194035731 : Int) * 1099511627776 = (5157194035731 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F03AtanValue.lo))) = q11EdgeS001G000082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082F03.g.hi = N3.frac (2578597017869) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5157194035738 : Int) * 549755813888 = (2578597017869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F03AtanValue.hi))) = q11EdgeS001G000082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082F03.l.lo = N3.frac (976196657513) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976196657513 : Int) * 549755813888 = (976196657513 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.lo) = q11EdgeS001G000082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082F03.l.hi = N3.frac (1952393315027) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952393315027 : Int) * 1099511627776 = (1952393315027 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F03LogValue.hi) = q11EdgeS001G000082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082F03.a.lo = N3.frac (1713870338449) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1713870338449 : Int) * 1099511627776 = (1713870338449 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G000082F03AtanValue.lo = q11EdgeS001G000082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082F03.a.hi = N3.frac (1713870338451) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1713870338451 : Int) * 1099511627776 = (1713870338451 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G000082F03AtanValue.hi = q11EdgeS001G000082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082F03_exact : edge (q11EdgeS001G000082X + frequencyEdge 3) q11EdgeS001G000082Y = q11EdgeS001G000082F03 := by
  rw [q11EdgeS001G000082F03U_exact]
  exact q11EdgeS001G000082F03AtU_exact

end Li2Lean.P0.Q11Data
end
