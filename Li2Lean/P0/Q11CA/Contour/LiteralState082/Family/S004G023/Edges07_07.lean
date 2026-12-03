/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G023.Coordinates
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
def q11EdgeS004G023082P07U : Rat := ((41655708121324258547 : Rat) / 45648901645762030625)
def q11EdgeS004G023082P07LogArgument : Rat := ((3084406959344454508192220920229302551209 : Rat) / 2083822221464455428127786446923437890625)
def q11EdgeS004G023082P07AtanArgument : Rat := ((41655708121324258547 : Rat) / 36731579604687500000)
theorem q11EdgeS004G023082P07U_exact : q11EdgeS004G023082X - pinnedEdge 7 = q11EdgeS004G023082P07U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45648901645762030625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 32 - (36 : Int) * 365191213166096245000) * (45648901645762030625 : Int) = (41655708121324258547 : Int) * 365191213166096245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G023082X - pinnedEdge 7) = N3.frac (41655708121324258547) (45648901645762030625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082P07U = N3.frac (41655708121324258547) (45648901645762030625) := rfl
  have hInt9 : (45648901645762030625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45648901645762030625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41655708121324258547 : Int) * 45648901645762030625 = (41655708121324258547 : Int) * 45648901645762030625 := rfl
  have hBridge12 : (q11EdgeS004G023082X - pinnedEdge 7) = q11EdgeS004G023082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082P07LogArgument_exact : q11EdgeS004G023082P07U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082P07LogArgument := by
  have hBridge1 : q11EdgeS004G023082P07U = N3.frac (41655708121324258547) (45648901645762030625) := rfl
  have hInt2 : (45648901645762030625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (45648901645762030625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2083822221464455428127786446923437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41655708121324258547 : Int) * (41655708121324258547 : Int) * (2083822221464455428127786446923437890625 : Int) = (1735198019088959789420248263979302551209 : Int) * 45648901645762030625 * 45648901645762030625 := rfl
  have hBridge6 : (q11EdgeS004G023082P07U * q11EdgeS004G023082P07U) = N3.frac (1735198019088959789420248263979302551209) (2083822221464455428127786446923437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07U ^ 2) = (q11EdgeS004G023082P07U * q11EdgeS004G023082P07U) := pow_two q11EdgeS004G023082P07U
  have hBridge8 : (q11EdgeS004G023082P07U ^ 2) = N3.frac (1735198019088959789420248263979302551209) (2083822221464455428127786446923437890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt10 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58770527367500000 : Int) * (58770527367500000 : Int) * (5334584886949005896007133304124001 : Int) = (3453974887054066480056250000000000 : Int) * 73038242633219249 * 73038242633219249 := rfl
  have hBridge14 : (q11EdgeS004G023082Y * q11EdgeS004G023082Y) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G023082Y ^ 2) = (q11EdgeS004G023082Y * q11EdgeS004G023082Y) := pow_two q11EdgeS004G023082Y
  have hBridge16 : (q11EdgeS004G023082Y ^ 2) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := hBridge15.trans hBridge14
  have hInt17 : (2083822221464455428127786446923437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2083822221464455428127786446923437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1735198019088959789420248263979302551209 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 2083822221464455428127786446923437890625) * (2083822221464455428127786446923437890625 : Int) = (3084406959344454508192220920229302551209 : Int) * 2083822221464455428127786446923437890625 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082P07U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (3084406959344454508192220920229302551209) (2083822221464455428127786446923437890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082P07LogArgument = N3.frac (3084406959344454508192220920229302551209) (2083822221464455428127786446923437890625) := rfl
  have hInt23 : (2083822221464455428127786446923437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2083822221464455428127786446923437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3084406959344454508192220920229302551209 : Int) * 2083822221464455428127786446923437890625 = (3084406959344454508192220920229302551209 : Int) * 2083822221464455428127786446923437890625 := rfl
  have hBridge26 : ((q11EdgeS004G023082P07U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082P07AtanArgument_exact : q11EdgeS004G023082P07U / q11EdgeS004G023082Y = q11EdgeS004G023082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G023082P07U = N3.frac (41655708121324258547) (45648901645762030625) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (45648901645762030625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36731579604687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41655708121324258547 : Int) * 73038242633219249 * (36731579604687500000 : Int) = (41655708121324258547 : Int) * 45648901645762030625 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082P07U / q11EdgeS004G023082Y) = N3.frac (41655708121324258547) (36731579604687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082P07AtanArgument = N3.frac (41655708121324258547) (36731579604687500000) := rfl
  have hInt10 : (36731579604687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36731579604687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (41655708121324258547 : Int) * 36731579604687500000 = (41655708121324258547 : Int) * 36731579604687500000 := rfl
  have hBridge13 : (q11EdgeS004G023082P07U / q11EdgeS004G023082Y) = q11EdgeS004G023082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082P07LogK : Int := 1
def q11EdgeS004G023082P07LogDown : Rat := ((406865480373 : Rat) / 549755813888)
def q11EdgeS004G023082P07LogUp : Rat := ((813730960747 : Rat) / 1099511627776)
def q11EdgeS004G023082P07LogY : Rat := ((-142890333515 : Rat) / 956621294261)
theorem q11EdgeS004G023082P07LogK_exact : logRed q11EdgeS004G023082P07LogArgument = q11EdgeS004G023082P07LogK := by
  have hBridge1 : q11EdgeS004G023082P07LogArgument = N3.frac (3084406959344454508192220920229302551209) (2083822221464455428127786446923437890625) := rfl
  have hInt2 : (2083822221464455428127786446923437890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (577835540907508907127095444419071404314 : Int) * 3084406959344454508192220920229302551209 + (-855293673986808837292866700452558790633 : Int) * 2083822221464455428127786446923437890625 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082P07LogArgument.num = (3084406959344454508192220920229302551209 : Int) ∧ q11EdgeS004G023082P07LogArgument.den = (2083822221464455428127786446923437890625 : Nat) := N3.canonical hInt2 (577835540907508907127095444419071404314) (-855293673986808837292866700452558790633) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3084406959344454508192220920229302551209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3084406959344454508192220920229302551209 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3084406959344454508192220920229302551209 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2083822221464455428127786446923437890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2083822221464455428127786446923437890625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2083822221464455428127786446923437890625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2083822221464455428127786446923437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4167644442928910856255572893846875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3084406959344454508192220920229302551209 : Int) * 1 * (4167644442928910856255572893846875781250 : Int) = (3084406959344454508192220920229302551209 : Int) * 2083822221464455428127786446923437890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082P07LogArgument / pow2z (1 : Int)) = N3.frac (3084406959344454508192220920229302551209) (4167644442928910856255572893846875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4167644442928910856255572893846875781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4167644442928910856255572893846875781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3084406959344454508192220920229302551209 : Int) * 3 ≤ (4 : Int) * 4167644442928910856255572893846875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7417356893682279900445628814699595471373 rfl
  have hBridge42 : (q11EdgeS004G023082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4167644442928910856255572893846875781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4167644442928910856255572893846875781249 rfl
  have hInt45 : (2 : Int) * 4167644442928910856255572893846875781250 ≤ (3084406959344454508192220920229302551209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 917931992175541812065516972994156091127 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G023082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3084406959344454508192220920229302551209 : Int) - (Nat.log2 2083822221464455428127786446923437890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G023082P07LogDown_exact : rdn (q11EdgeS004G023082P07LogArgument / pow2z q11EdgeS004G023082P07LogK) = q11EdgeS004G023082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P07LogArgument = N3.frac (3084406959344454508192220920229302551209) (2083822221464455428127786446923437890625) := rfl
  have hInt10 : (2083822221464455428127786446923437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4167644442928910856255572893846875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3084406959344454508192220920229302551209 : Int) * 1 * (4167644442928910856255572893846875781250 : Int) = (3084406959344454508192220920229302551209 : Int) * 2083822221464455428127786446923437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P07LogArgument / pow2z q11EdgeS004G023082P07LogK) = N3.frac (3084406959344454508192220920229302551209) (4167644442928910856255572893846875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4167644442928910856255572893846875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (813730960746 : Int) * 4167644442928910856255572893846875781250 ≤ (3084406959344454508192220920229302551209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173232940973516075267393965915353968684 rfl
  have hInt18 : (3084406959344454508192220920229302551209 : Int) * 1099511627776 < ((813730960746 : Int)+1) * 4167644442928910856255572893846875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3994411501955394780988178927931521812565 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082P07LogArgument / pow2z q11EdgeS004G023082P07LogK)) = N3.frac (813730960746) 1099511627776 := root129_rdn_cert (813730960746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P07LogDown = N3.frac (406865480373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813730960746 : Int) * 549755813888 = (406865480373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082P07LogArgument / pow2z q11EdgeS004G023082P07LogK)) = q11EdgeS004G023082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P07LogUp_exact : rup (q11EdgeS004G023082P07LogArgument / pow2z q11EdgeS004G023082P07LogK) = q11EdgeS004G023082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P07LogArgument = N3.frac (3084406959344454508192220920229302551209) (2083822221464455428127786446923437890625) := rfl
  have hInt10 : (2083822221464455428127786446923437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4167644442928910856255572893846875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3084406959344454508192220920229302551209 : Int) * 1 * (4167644442928910856255572893846875781250 : Int) = (3084406959344454508192220920229302551209 : Int) * 2083822221464455428127786446923437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P07LogArgument / pow2z q11EdgeS004G023082P07LogK) = N3.frac (3084406959344454508192220920229302551209) (4167644442928910856255572893846875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4167644442928910856255572893846875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((813730960747 : Int)-1) * 4167644442928910856255572893846875781250 < (3084406959344454508192220920229302551209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173232940973516075267393965915353968683 rfl
  have hInt18 : (3084406959344454508192220920229302551209 : Int) * 1099511627776 ≤ (813730960747 : Int) * 4167644442928910856255572893846875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3994411501955394780988178927931521812566 rfl
  have hBridge19 : (rup (q11EdgeS004G023082P07LogArgument / pow2z q11EdgeS004G023082P07LogK)) = N3.frac (813730960747) 1099511627776 := root129_rup_cert (813730960747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P07LogUp = N3.frac (813730960747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813730960747 : Int) * 1099511627776 = (813730960747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082P07LogArgument / pow2z q11EdgeS004G023082P07LogK)) = q11EdgeS004G023082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P07LogY_exact : logCoordinate q11EdgeS004G023082P07LogDown = q11EdgeS004G023082P07LogY := by
  have hBridge1 : q11EdgeS004G023082P07LogDown = N3.frac (406865480373) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((406865480373 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-142890333515 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082P07LogDown - (1 : Rat)) = N3.frac (-142890333515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((406865480373 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (956621294261 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082P07LogDown + (1 : Rat)) = N3.frac (956621294261) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142890333515 : Int) * 549755813888 * (956621294261 : Int) = (-142890333515 : Int) * 549755813888 * (956621294261 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082P07LogDown - (1 : Rat)) / (q11EdgeS004G023082P07LogDown + (1 : Rat))) = N3.frac (-142890333515) (956621294261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082P07LogDown = ((q11EdgeS004G023082P07LogDown - (1 : Rat)) / (q11EdgeS004G023082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082P07LogDown = N3.frac (-142890333515) (956621294261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt23 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142890333515 : Int) * 956621294261 = (-142890333515 : Int) * 956621294261 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082P07LogDown = q11EdgeS004G023082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082P07LogH0 : Rat := ((448120934248518939344973323685557658575466089605840136984032422002338249392727751300396215301971142831242553298080310269468 : Rat) / 444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493)
def q11EdgeS004G023082P07LogH1 : Rat := ((164210381629358339895278238580184444621507889129951322377256205339007478749877020831719177160237671 : Rat) / 486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533)
def q11EdgeS004G023082P07LogH2 : Rat := ((539710040701188453491796015299751627701179168961471291027756176928480599648 : Rat) / 2655482861520103209228807519964637812519962783583904573161496632473455978865)
def q11EdgeS004G023082P07LogH3 : Rat := ((84372780304685457714249852376508100483860155508159 : Rat) / 580354572527812180356745791228105684417569234562213)
def q11EdgeS004G023082P07LogH4 : Rat := ((10250126133677749657194356 : Rat) / 90597305762725484402075979)
def q11EdgeS004G023082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P07LogP1 : Rat := ((20417647412027932255225 : Rat) / 915124300633590751536121)
def q11EdgeS004G023082P07LogP2 : Rat := ((416880325841890919621212869666281954539800625 : Rat) / 837452485610118586373370550112706615321167726641)
def q11EdgeS004G023082P07LogP3 : Rat := ((8511715506051045263850053828806324730971435130158250058478114515625 : Rat) / 766373120207821994005427855689650162343423602765917625732033660165499561)
def q11EdgeS004G023082P07LogP4 : Rat := ((173789206074041146081260516541976034362226725450681201045174634833863196682227214750390625 : Rat) / 701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881)
def q11EdgeS004G023082P07LogP5 : Rat := ((3548366733636035211126972964810553444699707380472974645151666008461375302355799119926743714304161295605947265625 : Rat) / 641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601)
def q11EdgeS004G023082P07LogP6 : Rat := ((72449300855949801563643334486132448979195428836662185249556719134153099687887899548664070152726250446790444476385189802551328369140625 : Rat) / 587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721)
theorem q11EdgeS004G023082P07LogH6_exact : hsum (q11EdgeS004G023082P07LogY ^ 2) 6 0 = q11EdgeS004G023082P07LogH6 := by
  have hBridge1 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt2 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge6 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge8 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082P07LogH5_exact : hsum (q11EdgeS004G023082P07LogY ^ 2) 5 1 = q11EdgeS004G023082P07LogH5 := by
  have hBridge1 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt2 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge6 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge8 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20417647412027932255225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 915124300633590751536121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH6)) = q11EdgeS004G023082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 5 0 q11EdgeS004G023082P07LogH6 q11EdgeS004G023082P07LogH5 q11EdgeS004G023082P07LogH6_exact hBridge32
theorem q11EdgeS004G023082P07LogH4_exact : hsum (q11EdgeS004G023082P07LogY ^ 2) 4 2 = q11EdgeS004G023082P07LogH4 := by
  have hBridge1 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt2 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge6 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge8 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P07LogH4 = N3.frac (10250126133677749657194356) (90597305762725484402075979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10066367306969498266897331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20417647412027932255225 : Int) * (1 : Int) * (10066367306969498266897331 : Int) = (20417647412027932255225 : Int) * 915124300633590751536121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH5) = N3.frac (20417647412027932255225) (10066367306969498266897331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10066367306969498266897331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90597305762725484402075979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10066367306969498266897331 + (20417647412027932255225 : Int) * 9) * (90597305762725484402075979 : Int) = (10250126133677749657194356 : Int) * 9 * 10066367306969498266897331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH5)) = N3.frac (10250126133677749657194356) (90597305762725484402075979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90597305762725484402075979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90597305762725484402075979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10250126133677749657194356 : Int) * 90597305762725484402075979 = (10250126133677749657194356 : Int) * 90597305762725484402075979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH5)) = q11EdgeS004G023082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 4 1 q11EdgeS004G023082P07LogH5 q11EdgeS004G023082P07LogH4 q11EdgeS004G023082P07LogH5_exact hBridge32
theorem q11EdgeS004G023082P07LogH3_exact : hsum (q11EdgeS004G023082P07LogY ^ 2) 3 3 = q11EdgeS004G023082P07LogH3 := by
  have hBridge1 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt2 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge6 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge8 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P07LogH3 = N3.frac (84372780304685457714249852376508100483860155508159) (580354572527812180356745791228105684417569234562213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P07LogH4 = N3.frac (10250126133677749657194356) (90597305762725484402075979) := rfl
  have hInt19 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90597305762725484402075979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82907796075401740050963684461157954916795604937459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20417647412027932255225 : Int) * (10250126133677749657194356 : Int) * (82907796075401740050963684461157954916795604937459 : Int) = (209283461326245380469452559335735081009221510100 : Int) * 915124300633590751536121 * 90597305762725484402075979 := rfl
  have hBridge23 : ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH4) = N3.frac (209283461326245380469452559335735081009221510100) (82907796075401740050963684461157954916795604937459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82907796075401740050963684461157954916795604937459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (580354572527812180356745791228105684417569234562213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82907796075401740050963684461157954916795604937459 + (209283461326245380469452559335735081009221510100 : Int) * 7) * (580354572527812180356745791228105684417569234562213 : Int) = (84372780304685457714249852376508100483860155508159 : Int) * 7 * 82907796075401740050963684461157954916795604937459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH4)) = N3.frac (84372780304685457714249852376508100483860155508159) (580354572527812180356745791228105684417569234562213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (580354572527812180356745791228105684417569234562213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (580354572527812180356745791228105684417569234562213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84372780304685457714249852376508100483860155508159 : Int) * 580354572527812180356745791228105684417569234562213 = (84372780304685457714249852376508100483860155508159 : Int) * 580354572527812180356745791228105684417569234562213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH4)) = q11EdgeS004G023082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 3 2 q11EdgeS004G023082P07LogH4 q11EdgeS004G023082P07LogH3 q11EdgeS004G023082P07LogH4_exact hBridge32
theorem q11EdgeS004G023082P07LogH2_exact : hsum (q11EdgeS004G023082P07LogY ^ 2) 2 4 = q11EdgeS004G023082P07LogH2 := by
  have hBridge1 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt2 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge6 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge8 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P07LogH2 = N3.frac (539710040701188453491796015299751627701179168961471291027756176928480599648) (2655482861520103209228807519964637812519962783583904573161496632473455978865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P07LogH3 = N3.frac (84372780304685457714249852376508100483860155508159) (580354572527812180356745791228105684417569234562213) := rfl
  have hInt19 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (580354572527812180356745791228105684417569234562213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531096572304020641845761503992927562503992556716780914632299326494691195773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20417647412027932255225 : Int) * (84372780304685457714249852376508100483860155508159 : Int) * (531096572304020641845761503992927562503992556716780914632299326494691195773 : Int) = (1722693679433562329206902261364813039437322448938075279091370086757880775 : Int) * 915124300633590751536121 * 580354572527812180356745791228105684417569234562213 := rfl
  have hBridge23 : ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH3) = N3.frac (1722693679433562329206902261364813039437322448938075279091370086757880775) (531096572304020641845761503992927562503992556716780914632299326494691195773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (531096572304020641845761503992927562503992556716780914632299326494691195773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2655482861520103209228807519964637812519962783583904573161496632473455978865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 531096572304020641845761503992927562503992556716780914632299326494691195773 + (1722693679433562329206902261364813039437322448938075279091370086757880775 : Int) * 5) * (2655482861520103209228807519964637812519962783583904573161496632473455978865 : Int) = (539710040701188453491796015299751627701179168961471291027756176928480599648 : Int) * 5 * 531096572304020641845761503992927562503992556716780914632299326494691195773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH3)) = N3.frac (539710040701188453491796015299751627701179168961471291027756176928480599648) (2655482861520103209228807519964637812519962783583904573161496632473455978865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2655482861520103209228807519964637812519962783583904573161496632473455978865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2655482861520103209228807519964637812519962783583904573161496632473455978865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (539710040701188453491796015299751627701179168961471291027756176928480599648 : Int) * 2655482861520103209228807519964637812519962783583904573161496632473455978865 = (539710040701188453491796015299751627701179168961471291027756176928480599648 : Int) * 2655482861520103209228807519964637812519962783583904573161496632473455978865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH3)) = q11EdgeS004G023082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 2 3 q11EdgeS004G023082P07LogH3 q11EdgeS004G023082P07LogH2 q11EdgeS004G023082P07LogH3_exact hBridge32
theorem q11EdgeS004G023082P07LogH1_exact : hsum (q11EdgeS004G023082P07LogY ^ 2) 1 5 = q11EdgeS004G023082P07LogH1 := by
  have hBridge1 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt2 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge6 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge8 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P07LogH1 = N3.frac (164210381629358339895278238580184444621507889129951322377256205339007478749877020831719177160237671) (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P07LogH2 = N3.frac (539710040701188453491796015299751627701179168961471291027756176928480599648) (2655482861520103209228807519964637812519962783583904573161496632473455978865) := rfl
  have hInt19 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2655482861520103209228807519964637812519962783583904573161496632473455978865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20417647412027932255225 : Int) * (539710040701188453491796015299751627701179168961471291027756176928480599648 : Int) * (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 : Int) = (2203921863153622082273082401772128422863751807167710709909209988064660712517646377531365796232160 : Int) * 915124300633590751536121 * 2655482861520103209228807519964637812519962783583904573161496632473455978865 := rfl
  have hBridge23 : ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH2) = N3.frac (2203921863153622082273082401772128422863751807167710709909209988064660712517646377531365796232160) (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 + (2203921863153622082273082401772128422863751807167710709909209988064660712517646377531365796232160 : Int) * 3) * (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 : Int) = (164210381629358339895278238580184444621507889129951322377256205339007478749877020831719177160237671 : Int) * 3 * 486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH2)) = N3.frac (164210381629358339895278238580184444621507889129951322377256205339007478749877020831719177160237671) (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164210381629358339895278238580184444621507889129951322377256205339007478749877020831719177160237671 : Int) * 486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 = (164210381629358339895278238580184444621507889129951322377256205339007478749877020831719177160237671 : Int) * 486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH2)) = q11EdgeS004G023082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 1 4 q11EdgeS004G023082P07LogH2 q11EdgeS004G023082P07LogH1 q11EdgeS004G023082P07LogH2_exact hBridge32
theorem q11EdgeS004G023082P07LogH0_exact : hsum (q11EdgeS004G023082P07LogY ^ 2) 0 6 = q11EdgeS004G023082P07LogH0 := by
  have hBridge1 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt2 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge6 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge8 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P07LogH0 = N3.frac (448120934248518939344973323685557658575466089605840136984032422002338249392727751300396215301971142831242553298080310269468) (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P07LogH1 = N3.frac (164210381629358339895278238580184444621507889129951322377256205339007478749877020831719177160237671) (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533) := rfl
  have hInt19 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20417647412027932255225 : Int) * (164210381629358339895278238580184444621507889129951322377256205339007478749877020831719177160237671 : Int) * (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 : Int) = (3352789673502787418073709967469558691741398025566476385905491652129394405208815714247646473939730414430024201348031580975 : Int) * 915124300633590751536121 * 486019379298614153439015468535236948595932411968350835002040986052828454112078123362563434092016533 := rfl
  have hBridge23 : ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH1) = N3.frac (3352789673502787418073709967469558691741398025566476385905491652129394405208815714247646473939730414430024201348031580975) (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 + (3352789673502787418073709967469558691741398025566476385905491652129394405208815714247646473939730414430024201348031580975 : Int) * 1) * (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 : Int) = (448120934248518939344973323685557658575466089605840136984032422002338249392727751300396215301971142831242553298080310269468 : Int) * 1 * 444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH1)) = N3.frac (448120934248518939344973323685557658575466089605840136984032422002338249392727751300396215301971142831242553298080310269468) (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (448120934248518939344973323685557658575466089605840136984032422002338249392727751300396215301971142831242553298080310269468 : Int) * 444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 = (448120934248518939344973323685557658575466089605840136984032422002338249392727751300396215301971142831242553298080310269468 : Int) * 444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P07LogY ^ 2) * q11EdgeS004G023082P07LogH1)) = q11EdgeS004G023082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 0 5 q11EdgeS004G023082P07LogH1 q11EdgeS004G023082P07LogH0 q11EdgeS004G023082P07LogH1_exact hBridge32
theorem q11EdgeS004G023082P07LogP0_exact : (q11EdgeS004G023082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P07LogP0 := by
  have hBridge1 : q11EdgeS004G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082P07LogP1_exact : (q11EdgeS004G023082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P07LogP1 := by
  have hBridge1 : q11EdgeS004G023082P07LogP1 = N3.frac (20417647412027932255225) (915124300633590751536121) := rfl
  have hBridge2 : q11EdgeS004G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt4 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge8 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge10 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20417647412027932255225 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 1 * 915124300633590751536121 := rfl
  have hBridge15 : (q11EdgeS004G023082P07LogP0 * (q11EdgeS004G023082P07LogY ^ 2)) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20417647412027932255225 : Int) * 915124300633590751536121 = (20417647412027932255225 : Int) * 915124300633590751536121 := rfl
  have hBridge19 : (q11EdgeS004G023082P07LogP0 * (q11EdgeS004G023082P07LogY ^ 2)) = q11EdgeS004G023082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 0 q11EdgeS004G023082P07LogP0 q11EdgeS004G023082P07LogP1 q11EdgeS004G023082P07LogP0_exact hBridge19
theorem q11EdgeS004G023082P07LogP2_exact : (q11EdgeS004G023082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P07LogP2 := by
  have hBridge1 : q11EdgeS004G023082P07LogP2 = N3.frac (416880325841890919621212869666281954539800625) (837452485610118586373370550112706615321167726641) := rfl
  have hBridge2 : q11EdgeS004G023082P07LogP1 = N3.frac (20417647412027932255225) (915124300633590751536121) := rfl
  have hBridge3 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt4 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge8 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge10 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge9.trans hBridge8
  have hInt11 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837452485610118586373370550112706615321167726641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20417647412027932255225 : Int) * (20417647412027932255225 : Int) * (837452485610118586373370550112706615321167726641 : Int) = (416880325841890919621212869666281954539800625 : Int) * 915124300633590751536121 * 915124300633590751536121 := rfl
  have hBridge15 : (q11EdgeS004G023082P07LogP1 * (q11EdgeS004G023082P07LogY ^ 2)) = N3.frac (416880325841890919621212869666281954539800625) (837452485610118586373370550112706615321167726641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837452485610118586373370550112706615321167726641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837452485610118586373370550112706615321167726641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (416880325841890919621212869666281954539800625 : Int) * 837452485610118586373370550112706615321167726641 = (416880325841890919621212869666281954539800625 : Int) * 837452485610118586373370550112706615321167726641 := rfl
  have hBridge19 : (q11EdgeS004G023082P07LogP1 * (q11EdgeS004G023082P07LogY ^ 2)) = q11EdgeS004G023082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 1 q11EdgeS004G023082P07LogP1 q11EdgeS004G023082P07LogP2 q11EdgeS004G023082P07LogP1_exact hBridge19
theorem q11EdgeS004G023082P07LogP3_exact : (q11EdgeS004G023082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P07LogP3 := by
  have hBridge1 : q11EdgeS004G023082P07LogP3 = N3.frac (8511715506051045263850053828806324730971435130158250058478114515625) (766373120207821994005427855689650162343423602765917625732033660165499561) := rfl
  have hBridge2 : q11EdgeS004G023082P07LogP2 = N3.frac (416880325841890919621212869666281954539800625) (837452485610118586373370550112706615321167726641) := rfl
  have hBridge3 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt4 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge8 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge10 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge9.trans hBridge8
  have hInt11 : (837452485610118586373370550112706615321167726641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (766373120207821994005427855689650162343423602765917625732033660165499561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (416880325841890919621212869666281954539800625 : Int) * (20417647412027932255225 : Int) * (766373120207821994005427855689650162343423602765917625732033660165499561 : Int) = (8511715506051045263850053828806324730971435130158250058478114515625 : Int) * 837452485610118586373370550112706615321167726641 * 915124300633590751536121 := rfl
  have hBridge15 : (q11EdgeS004G023082P07LogP2 * (q11EdgeS004G023082P07LogY ^ 2)) = N3.frac (8511715506051045263850053828806324730971435130158250058478114515625) (766373120207821994005427855689650162343423602765917625732033660165499561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (766373120207821994005427855689650162343423602765917625732033660165499561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (766373120207821994005427855689650162343423602765917625732033660165499561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8511715506051045263850053828806324730971435130158250058478114515625 : Int) * 766373120207821994005427855689650162343423602765917625732033660165499561 = (8511715506051045263850053828806324730971435130158250058478114515625 : Int) * 766373120207821994005427855689650162343423602765917625732033660165499561 := rfl
  have hBridge19 : (q11EdgeS004G023082P07LogP2 * (q11EdgeS004G023082P07LogY ^ 2)) = q11EdgeS004G023082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 2 q11EdgeS004G023082P07LogP2 q11EdgeS004G023082P07LogP3 q11EdgeS004G023082P07LogP2_exact hBridge19
theorem q11EdgeS004G023082P07LogP4_exact : (q11EdgeS004G023082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P07LogP4 := by
  have hBridge1 : q11EdgeS004G023082P07LogP4 = N3.frac (173789206074041146081260516541976034362226725450681201045174634833863196682227214750390625) (701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881) := rfl
  have hBridge2 : q11EdgeS004G023082P07LogP3 = N3.frac (8511715506051045263850053828806324730971435130158250058478114515625) (766373120207821994005427855689650162343423602765917625732033660165499561) := rfl
  have hBridge3 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt4 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge8 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge10 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge9.trans hBridge8
  have hInt11 : (766373120207821994005427855689650162343423602765917625732033660165499561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8511715506051045263850053828806324730971435130158250058478114515625 : Int) * (20417647412027932255225 : Int) * (701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881 : Int) = (173789206074041146081260516541976034362226725450681201045174634833863196682227214750390625 : Int) * 766373120207821994005427855689650162343423602765917625732033660165499561 * 915124300633590751536121 := rfl
  have hBridge15 : (q11EdgeS004G023082P07LogP3 * (q11EdgeS004G023082P07LogY ^ 2)) = N3.frac (173789206074041146081260516541976034362226725450681201045174634833863196682227214750390625) (701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173789206074041146081260516541976034362226725450681201045174634833863196682227214750390625 : Int) * 701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881 = (173789206074041146081260516541976034362226725450681201045174634833863196682227214750390625 : Int) * 701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881 := rfl
  have hBridge19 : (q11EdgeS004G023082P07LogP3 * (q11EdgeS004G023082P07LogY ^ 2)) = q11EdgeS004G023082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 3 q11EdgeS004G023082P07LogP3 q11EdgeS004G023082P07LogP4 q11EdgeS004G023082P07LogP3_exact hBridge19
theorem q11EdgeS004G023082P07LogP5_exact : (q11EdgeS004G023082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P07LogP5 := by
  have hBridge1 : q11EdgeS004G023082P07LogP5 = N3.frac (3548366733636035211126972964810553444699707380472974645151666008461375302355799119926743714304161295605947265625) (641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601) := rfl
  have hBridge2 : q11EdgeS004G023082P07LogP4 = N3.frac (173789206074041146081260516541976034362226725450681201045174634833863196682227214750390625) (701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881) := rfl
  have hBridge3 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt4 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge8 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge10 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge9.trans hBridge8
  have hInt11 : (701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173789206074041146081260516541976034362226725450681201045174634833863196682227214750390625 : Int) * (20417647412027932255225 : Int) * (641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601 : Int) = (3548366733636035211126972964810553444699707380472974645151666008461375302355799119926743714304161295605947265625 : Int) * 701326665654565877978377299473646390470320940791271046178991321865553324837053569065748101142881 * 915124300633590751536121 := rfl
  have hBridge15 : (q11EdgeS004G023082P07LogP4 * (q11EdgeS004G023082P07LogY ^ 2)) = N3.frac (3548366733636035211126972964810553444699707380472974645151666008461375302355799119926743714304161295605947265625) (641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3548366733636035211126972964810553444699707380472974645151666008461375302355799119926743714304161295605947265625 : Int) * 641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601 = (3548366733636035211126972964810553444699707380472974645151666008461375302355799119926743714304161295605947265625 : Int) * 641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601 := rfl
  have hBridge19 : (q11EdgeS004G023082P07LogP4 * (q11EdgeS004G023082P07LogY ^ 2)) = q11EdgeS004G023082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 4 q11EdgeS004G023082P07LogP4 q11EdgeS004G023082P07LogP5 q11EdgeS004G023082P07LogP4_exact hBridge19
theorem q11EdgeS004G023082P07LogP6_exact : (q11EdgeS004G023082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P07LogP6 := by
  have hBridge1 : q11EdgeS004G023082P07LogP6 = N3.frac (72449300855949801563643334486132448979195428836662185249556719134153099687887899548664070152726250446790444476385189802551328369140625) (587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721) := rfl
  have hBridge2 : q11EdgeS004G023082P07LogP5 = N3.frac (3548366733636035211126972964810553444699707380472974645151666008461375302355799119926743714304161295605947265625) (641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601) := rfl
  have hBridge3 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hInt4 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge8 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge10 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge9.trans hBridge8
  have hInt11 : (641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3548366733636035211126972964810553444699707380472974645151666008461375302355799119926743714304161295605947265625 : Int) * (20417647412027932255225 : Int) * (587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721 : Int) = (72449300855949801563643334486132448979195428836662185249556719134153099687887899548664070152726250446790444476385189802551328369140625 : Int) * 641801074422822730053246195841396969529184259134594026837123997619348997095986920037732422551271879389339868826453504601 * 915124300633590751536121 := rfl
  have hBridge15 : (q11EdgeS004G023082P07LogP5 * (q11EdgeS004G023082P07LogY ^ 2)) = N3.frac (72449300855949801563643334486132448979195428836662185249556719134153099687887899548664070152726250446790444476385189802551328369140625) (587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72449300855949801563643334486132448979195428836662185249556719134153099687887899548664070152726250446790444476385189802551328369140625 : Int) * 587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721 = (72449300855949801563643334486132448979195428836662185249556719134153099687887899548664070152726250446790444476385189802551328369140625 : Int) * 587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721 := rfl
  have hBridge19 : (q11EdgeS004G023082P07LogP5 * (q11EdgeS004G023082P07LogY ^ 2)) = q11EdgeS004G023082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07LogY ^ 2) 5 q11EdgeS004G023082P07LogP5 q11EdgeS004G023082P07LogP6 q11EdgeS004G023082P07LogP5_exact hBridge19
def q11EdgeS004G023082P07LogPositive : QI := ⟨((215589816315 : Rat) / 549755813888), ((107794908179 : Rat) / 274877906944)⟩
theorem q11EdgeS004G023082P07LogPositive_exact : logPos q11EdgeS004G023082P07LogArgument q11EdgeS004G023082P07LogK = q11EdgeS004G023082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082P07LogArgument q11EdgeS004G023082P07LogK q11EdgeS004G023082P07LogDown q11EdgeS004G023082P07LogUp q11EdgeS004G023082P07LogY q11EdgeS004G023082P07LogH0 q11EdgeS004G023082P07LogP6 q11EdgeS004G023082P07LogPositive
    q11EdgeS004G023082P07LogDown_exact q11EdgeS004G023082P07LogUp_exact q11EdgeS004G023082P07LogY_exact q11EdgeS004G023082P07LogH0_exact q11EdgeS004G023082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P07LogDown = N3.frac (406865480373) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G023082P07LogUp = N3.frac (813730960747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082P07LogY = N3.frac (-142890333515) (956621294261) := rfl
  have hBridge7 : q11EdgeS004G023082P07LogH0 = N3.frac (448120934248518939344973323685557658575466089605840136984032422002338249392727751300396215301971142831242553298080310269468) (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493) := rfl
  have hBridge8 : q11EdgeS004G023082P07LogP6 = N3.frac (72449300855949801563643334486132448979195428836662185249556719134153099687887899548664070152726250446790444476385189802551328369140625) (587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (406865480373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406865480372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (956621294261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956621294260 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142890333515 : Int) * 1 < (0 : Int) * 956621294261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142890333514 rfl
  have hBridge16 : q11EdgeS004G023082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082P07LogY) = N3.frac (142890333515) (956621294261) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142890333515) (956621294261))
  have hInt18 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142890333515 : Int) * (448120934248518939344973323685557658575466089605840136984032422002338249392727751300396215301971142831242553298080310269468 : Int) * (425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 : Int) = (-64032149749824257137797293860207382822610849340351372065421679009487336565568114598909590156142403036061949802622858743658962041620020 : Int) * 956621294261 * 444768144575016151926899613718088099883724691580273660598126930350208854987518935586148568828031412416812529096732278688493 := rfl
  have hBridge22 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0) = N3.frac (-64032149749824257137797293860207382822610849340351372065421679009487336565568114598909590156142403036061949802622858743658962041620020) (425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64032149749824257137797293860207382822610849340351372065421679009487336565568114598909590156142403036061949802622858743658962041620020 : Int) * (425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 : Int) = (-128064299499648514275594587720414765645221698680702744130843358018974673131136229197819180312284806072123899605245717487317924083240040 : Int) * 1 * 425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) = N3.frac (-128064299499648514275594587720414765645221698680702744130843358018974673131136229197819180312284806072123899605245717487317924083240040) (425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (561850241330708541879921052648486119794892671484598158123145605955129799323427202135047065587963531649924667186505756030802564703978143755520490210802274181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142890333515 : Int) * (72449300855949801563643334486132448979195428836662185249556719134153099687887899548664070152726250446790444476385189802551328369140625 : Int) * (561850241330708541879921052648486119794892671484598158123145605955129799323427202135047065587963531649924667186505756030802564703978143755520490210802274181 : Int) = (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875 : Int) * 956621294261 * 587327759377072779944312066591965984832436261285369520456926146069953650016878360937512032199518330234712905099983785014623348761836624691192721 := rfl
  have hBridge32 : ((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) = N3.frac (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875) (561850241330708541879921052648486119794892671484598158123145605955129799323427202135047065587963531649924667186505756030802564703978143755520490210802274181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (956621294261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142890333515 : Int) * (-142890333515 : Int) * (915124300633590751536121 : Int) = (20417647412027932255225 : Int) * 956621294261 * 956621294261 := rfl
  have hBridge37 : (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) = N3.frac (20417647412027932255225) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082P07LogY ^ 2) = (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogY) := pow_two q11EdgeS004G023082P07LogY
  have hBridge39 : (q11EdgeS004G023082P07LogY ^ 2) = N3.frac (20417647412027932255225) (915124300633590751536121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 915124300633590751536121 - (20417647412027932255225 : Int) * 1) * (915124300633590751536121 : Int) = (894706653221562819280896 : Int) * 1 * 915124300633590751536121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2)) = N3.frac (894706653221562819280896) (915124300633590751536121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (561850241330708541879921052648486119794892671484598158123145605955129799323427202135047065587963531649924667186505756030802564703978143755520490210802274181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (915124300633590751536121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (549314610796243714676371518600221245660133984705314503977415526503491948686077086048019625959195785846207620711550622704654429690684561649916450376521875456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (894706653221562819280896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875 : Int) * 915124300633590751536121 * (549314610796243714676371518600221245660133984705314503977415526503491948686077086048019625959195785846207620711550622704654429690684561649916450376521875456 : Int) = (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875 : Int) * 561850241330708541879921052648486119794892671484598158123145605955129799323427202135047065587963531649924667186505756030802564703978143755520490210802274181 * (894706653221562819280896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))) = N3.frac (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875) (549314610796243714676371518600221245660133984705314503977415526503491948686077086048019625959195785846207620711550622704654429690684561649916450376521875456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (549314610796243714676371518600221245660133984705314503977415526503491948686077086048019625959195785846207620711550622704654429690684561649916450376521875456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (274657305398121857338185759300110622830066992352657251988707763251745974343038543024009812979597892923103810355775311352327214845342280824958225188260937728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875 : Int) * (274657305398121857338185759300110622830066992352657251988707763251745974343038543024009812979597892923103810355775311352327214845342280824958225188260937728 : Int) = (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875 : Int) * 1 * 549314610796243714676371518600221245660133984705314503977415526503491948686077086048019625959195785846207620711550622704654429690684561649916450376521875456 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2)))) = N3.frac (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875) (274657305398121857338185759300110622830066992352657251988707763251745974343038543024009812979597892923103810355775311352327214845342280824958225188260937728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G023082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G023082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G023082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((813730960747 : Int) * 549755813888 - (406865480373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G023082P07LogUp - q11EdgeS004G023082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (813730960746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (406865480373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (813730960746 : Int) = (1 : Int) * 1099511627776 * (406865480373 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082P07LogUp - q11EdgeS004G023082P07LogDown) / q11EdgeS004G023082P07LogDown) = N3.frac (1) (813730960746) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (274657305398121857338185759300110622830066992352657251988707763251745974343038543024009812979597892923103810355775311352327214845342280824958225188260937728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128064299499648514275594587720414765645221698680702744130843358018974673131136229197819180312284806072123899605245717487317924083240040 : Int) * 274657305398121857338185759300110622830066992352657251988707763251745974343038543024009812979597892923103810355775311352327214845342280824958225188260937728 - (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875 : Int) * 425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673) * (1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096 : Int) = (-578686771802235750155420012845734621461050501315865113766745474362418331692714116339089587952294039720741812017765466647761461253647139273213684073008698205 : Int) * 425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 * 274657305398121857338185759300110622830066992352657251988707763251745974343038543024009812979597892923103810355775311352327214845342280824958225188260937728 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))))) = N3.frac (-578686771802235750155420012845734621461050501315865113766745474362418331692714116339089587952294039720741812017765466647761461253647139273213684073008698205) (1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-578686771802235750155420012845734621461050501315865113766745474362418331692714116339089587952294039720741812017765466647761461253647139273213684073008698205 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096) * (916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 : Int) = (359515565012008828067968368160622902327988662646670145033426492433896295185477584096286751306728358505599233139628359574501884257427908174579869480587837391477196810568191 : Int) * 1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))))) + ((q11EdgeS004G023082P07LogK : Rat) * L2.lo)) = N3.frac (359515565012008828067968368160622902327988662646670145033426492433896295185477584096286751306728358505599233139628359574501884257427908174579869480587837391477196810568191) (916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (274657305398121857338185759300110622830066992352657251988707763251745974343038543024009812979597892923103810355775311352327214845342280824958225188260937728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (640867045928951000455766771700258119936822982156200254640318114254073940133756600389356230285728416820575557496809059822096834639131988591569192105942188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128064299499648514275594587720414765645221698680702744130843358018974673131136229197819180312284806072123899605245717487317924083240040 : Int) * 274657305398121857338185759300110622830066992352657251988707763251745974343038543024009812979597892923103810355775311352327214845342280824958225188260937728 + (10352304762235242117527064563230166777100956122834108109697873102988318441473344372441426956820410912837304372545769312493136308572784940185546875 : Int) * 425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673) * (640867045928951000455766771700258119936822982156200254640318114254073940133756600389356230285728416820575557496809059822096834639131988591569192105942188032 : Int) = (-192895590552434494494708874400118572525276055478817242682355986942216036083625886052820922246038020775085353079347735144040230292914410317731564970137013985 : Int) * 425474678109415517061290517536018388497190958068924438577948423503975796849823229161666534576504249682935067580716753704801921307638673 * 274657305398121857338185759300110622830066992352657251988707763251745974343038543024009812979597892923103810355775311352327214845342280824958225188260937728 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))))) = N3.frac (-192895590552434494494708874400118572525276055478817242682355986942216036083625886052820922246038020775085353079347735144040230292914410317731564970137013985) (640867045928951000455766771700258119936822982156200254640318114254073940133756600389356230285728416820575557496809059822096834639131988591569192105942188032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (640867045928951000455766771700258119936822982156200254640318114254073940133756600389356230285728416820575557496809059822096834639131988591569192105942188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (813730960746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-192895590552434494494708874400118572525276055478817242682355986942216036083625886052820922246038020775085353079347735144040230292914410317731564970137013985 : Int) * 813730960746 + (1 : Int) * 640867045928951000455766771700258119936822982156200254640318114254073940133756600389356230285728416820575557496809059822096834639131988591569192105942188032) * (1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096 : Int) = (-578686771654940784716926860122598080015751090421065794790957495821282517332769428633199858497137291399533245226060046502600557322507063079029977456809634979 : Int) * 640867045928951000455766771700258119936822982156200254640318114254073940133756600389356230285728416820575557496809059822096834639131988591569192105942188032 * 813730960746 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))))) + ((q11EdgeS004G023082P07LogUp - q11EdgeS004G023082P07LogDown) / q11EdgeS004G023082P07LogDown)) = N3.frac (-578686771654940784716926860122598080015751090421065794790957495821282517332769428633199858497137291399533245226060046502600557322507063079029977456809634979) (1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-578686771654940784716926860122598080015751090421065794790957495821282517332769428633199858497137291399533245226060046502600557322507063079029977456809634979 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096) * (916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 : Int) = (359515565082244540806203724425177590994650264290184822718018952821891259367313541646646454025252346334033526639843224970821574295932748726742992191825010086529681120869889 : Int) * 1922601137786853001367300315100774359810468946468600763920954342762221820401269801168068690857185250461726672490427179466290503917395965774707576317826564096 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))))) + ((q11EdgeS004G023082P07LogUp - q11EdgeS004G023082P07LogDown) / q11EdgeS004G023082P07LogDown)) + ((q11EdgeS004G023082P07LogK : Rat) * L2.hi)) = N3.frac (359515565082244540806203724425177590994650264290184822718018952821891259367313541646646454025252346334033526639843224970821574295932748726742992191825010086529681120869889) (916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (431179632630 : Int) * 916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 ≤ (359515565012008828067968368160622902327988662646670145033426492433896295185477584096286751306728358505599233139628359574501884257427908174579869480587837391477196810568191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 713620551286456549171478142698061375096929249253187158336325736494966334254581118813938352687731595236191562050684687189710652963081600411824360632450414373347205857673216 rfl
  have hInt115 : (359515565012008828067968368160622902327988662646670145033426492433896295185477584096286751306728358505599233139628359574501884257427908174579869480587837391477196810568191 : Int) * 1099511627776 < ((431179632630 : Int)+1) * 916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203147111613921201877229969589829230739208973664656070919805599126973239224723100035276530571653156303862126232485621622569288556367617277073523887997585626652794142326783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))))) + ((q11EdgeS004G023082P07LogK : Rat) * L2.lo))) = N3.frac (431179632630) 1099511627776 := root129_rdn_cert (431179632630 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((431179632716 : Int)-1) * 916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 < (359515565082244540806203724425177590994650264290184822718018952821891259367313541646646454025252346334033526639843224970821574295932748726742992191825010086529681120869889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13352045579042470267093225881356565841280435970751507946305805091372326917356746990435480984629178213411315641406192062144976574107786967122333131548300145867859494436863 rfl
  have hInt119 : (359515565082244540806203724425177590994650264290184822718018952821891259367313541646646454025252346334033526639843224970821574295932748726742992191825010086529681120869889 : Int) * 1099511627776 ≤ (431179632716 : Int) * 916767662900377751048708112287890605836138222917843229256131335621939573479304218849214883259384751540053688283170308812279941519449217688897884520448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 903415617321335280781614886406534039994857786947091721309825530530567246561947471858779402274755573326642372641764116750134964945341430721775551388899699854132140505563136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))))) + ((q11EdgeS004G023082P07LogUp - q11EdgeS004G023082P07LogDown) / q11EdgeS004G023082P07LogDown)) + ((q11EdgeS004G023082P07LogK : Rat) * L2.hi))) = N3.frac (431179632716) 1099511627776 := root129_rup_cert (431179632716 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082P07LogPositive.lo = N3.frac (215589816315) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G023082P07LogPositive.hi = N3.frac (107794908179) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (431179632630 : Int) * 549755813888 = (215589816315 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))))) + ((q11EdgeS004G023082P07LogK : Rat) * L2.lo))) = q11EdgeS004G023082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (431179632716 : Int) * 274877906944 = (107794908179 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082P07LogY * q11EdgeS004G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P07LogY) * q11EdgeS004G023082P07LogP6) / ((1 : Rat) - (q11EdgeS004G023082P07LogY ^ 2))))) + ((q11EdgeS004G023082P07LogUp - q11EdgeS004G023082P07LogDown) / q11EdgeS004G023082P07LogDown)) + ((q11EdgeS004G023082P07LogK : Rat) * L2.hi))) = q11EdgeS004G023082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082P07LogValue : QI := ⟨((215589816315 : Rat) / 549755813888), ((107794908179 : Rat) / 274877906944)⟩
theorem q11EdgeS004G023082P07LogValue_exact : logI q11EdgeS004G023082P07LogArgument = q11EdgeS004G023082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082P07LogArgument q11EdgeS004G023082P07LogK q11EdgeS004G023082P07LogPositive q11EdgeS004G023082P07LogValue q11EdgeS004G023082P07LogK_exact q11EdgeS004G023082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P07LogArgument = N3.frac (3084406959344454508192220920229302551209) (2083822221464455428127786446923437890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2083822221464455428127786446923437890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2083822221464455428127786446923437890624 rfl
  have hInt7 : (0 : Int) * 2083822221464455428127786446923437890625 < (3084406959344454508192220920229302551209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3084406959344454508192220920229302551208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P07LogPositive.lo = N3.frac (215589816315) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G023082P07LogPositive.hi = N3.frac (107794908179) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G023082P07LogValue.lo = N3.frac (215589816315) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G023082P07LogValue.hi = N3.frac (107794908179) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (215589816315 : Int) * 549755813888 = (215589816315 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G023082P07LogPositive.lo = q11EdgeS004G023082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (107794908179 : Int) * 274877906944 = (107794908179 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G023082P07LogPositive.hi = q11EdgeS004G023082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082P07AtanMagnitude : Rat := ((41655708121324258547 : Rat) / 36731579604687500000)
def q11EdgeS004G023082P07AtanReduced : Rat := ((36731579604687500000 : Rat) / 41655708121324258547)
def q11EdgeS004G023082P07AtanRatio : Rat := ((21959194054777224359 : Rat) / 276817571299359534188)
def q11EdgeS004G023082P07AtanDown : Rat := ((87221302775 : Rat) / 1099511627776)
def q11EdgeS004G023082P07AtanUp : Rat := ((10902662847 : Rat) / 137438953472)
def q11EdgeS004G023082P07AtanIndex : Nat := 3
theorem q11EdgeS004G023082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082P07AtanArgument = q11EdgeS004G023082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082P07AtanArgument = N3.frac (41655708121324258547) (36731579604687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (36731579604687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36731579604687499999 rfl
  have hInt5 : (0 : Int) * 36731579604687500000 ≤ (41655708121324258547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41655708121324258547 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P07AtanMagnitude = N3.frac (41655708121324258547) (36731579604687500000) := rfl
  have hInt8 : (36731579604687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36731579604687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41655708121324258547 : Int) * 36731579604687500000 = (41655708121324258547 : Int) * 36731579604687500000 := rfl
  have hBridge11 : q11EdgeS004G023082P07AtanArgument = q11EdgeS004G023082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082P07AtanMagnitude = q11EdgeS004G023082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G023082P07AtanMagnitude = N3.frac (41655708121324258547) (36731579604687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (36731579604687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36731579604687499999 rfl
  have hInt5 : (1 : Int) * 36731579604687500000 < (41655708121324258547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4924128516636758546 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (36731579604687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 36731579604687500000 * (41655708121324258547 : Int) = (36731579604687500000 : Int) * 1 * (41655708121324258547 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082P07AtanMagnitude) = N3.frac (36731579604687500000) (41655708121324258547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082P07AtanReduced = N3.frac (36731579604687500000) (41655708121324258547) := rfl
  have hInt14 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (36731579604687500000 : Int) * 41655708121324258547 = (36731579604687500000 : Int) * 41655708121324258547 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082P07AtanMagnitude) = q11EdgeS004G023082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082P07AtanIndex_exact : atIdx q11EdgeS004G023082P07AtanReduced = q11EdgeS004G023082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G023082P07AtanReduced = N3.frac (36731579604687500000) (41655708121324258547) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (41655708121324258547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41655708121324258546 rfl
  have hInt12 : (1 : Int) * 41655708121324258547 ≤ (36731579604687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252196928716175741453 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (41655708121324258547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41655708121324258546 rfl
  have hInt24 : (3 : Int) * 41655708121324258547 ≤ (36731579604687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168885512473527224359 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (41655708121324258547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41655708121324258546 rfl
  have hInt36 : (5 : Int) * 41655708121324258547 ≤ (36731579604687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85574096230878707265 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G023082P07AtanIndex]
theorem q11EdgeS004G023082P07AtanRatio_exact : (q11EdgeS004G023082P07AtanReduced - (q11EdgeS004G023082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082P07AtanReduced * ((q11EdgeS004G023082P07AtanIndex : Rat) / 4)) = q11EdgeS004G023082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G023082P07AtanReduced = N3.frac (36731579604687500000) (41655708121324258547) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G023082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G023082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166622832485297034188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((36731579604687500000 : Int) * 4 - (3 : Int) * 41655708121324258547) * (166622832485297034188 : Int) = (21959194054777224359 : Int) * 41655708121324258547 * 4 := rfl
  have hBridge16 : (q11EdgeS004G023082P07AtanReduced - ((q11EdgeS004G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (21959194054777224359) (166622832485297034188) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36731579604687500000 : Int) * (3 : Int) * (41655708121324258547 : Int) = (27548684703515625000 : Int) * 41655708121324258547 * 4 := rfl
  have hBridge22 : (q11EdgeS004G023082P07AtanReduced * ((q11EdgeS004G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (27548684703515625000) (41655708121324258547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 41655708121324258547 + (27548684703515625000 : Int) * 1) * (41655708121324258547 : Int) = (69204392824839883547 : Int) * 1 * 41655708121324258547 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082P07AtanReduced * ((q11EdgeS004G023082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (69204392824839883547) (41655708121324258547) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (166622832485297034188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (41655708121324258547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (276817571299359534188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69204392824839883547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21959194054777224359 : Int) * 41655708121324258547 * (276817571299359534188 : Int) = (21959194054777224359 : Int) * 166622832485297034188 * (69204392824839883547 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P07AtanReduced - ((q11EdgeS004G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P07AtanReduced * ((q11EdgeS004G023082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21959194054777224359) (276817571299359534188) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082P07AtanRatio = N3.frac (21959194054777224359) (276817571299359534188) := rfl
  have hInt35 : (276817571299359534188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (276817571299359534188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21959194054777224359 : Int) * 276817571299359534188 = (21959194054777224359 : Int) * 276817571299359534188 := rfl
  have hBridge38 : ((q11EdgeS004G023082P07AtanReduced - ((q11EdgeS004G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P07AtanReduced * ((q11EdgeS004G023082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082P07AtanDown_exact : rdn q11EdgeS004G023082P07AtanRatio = q11EdgeS004G023082P07AtanDown := by
  have hBridge1 : q11EdgeS004G023082P07AtanRatio = N3.frac (21959194054777224359) (276817571299359534188) := rfl
  have hInt2 : 0 < (276817571299359534188 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87221302775 : Int) * 276817571299359534188 ≤ (21959194054777224359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75579569020736423884 rfl
  have hInt4 : (21959194054777224359 : Int) * 1099511627776 < ((87221302775 : Int)+1) * 276817571299359534188 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201238002278623110303 rfl
  have hBridge5 : (rdn q11EdgeS004G023082P07AtanRatio) = N3.frac (87221302775) 1099511627776 := root129_rdn_cert (87221302775 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87221302775 : Int) * 1099511627776 = (87221302775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082P07AtanRatio) = q11EdgeS004G023082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082P07AtanUp_exact : rup q11EdgeS004G023082P07AtanRatio = q11EdgeS004G023082P07AtanUp := by
  have hBridge1 : q11EdgeS004G023082P07AtanRatio = N3.frac (21959194054777224359) (276817571299359534188) := rfl
  have hInt2 : 0 < (276817571299359534188 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87221302776 : Int)-1) * 276817571299359534188 < (21959194054777224359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75579569020736423883 rfl
  have hInt4 : (21959194054777224359 : Int) * 1099511627776 ≤ (87221302776 : Int) * 276817571299359534188 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201238002278623110304 rfl
  have hBridge5 : (rup q11EdgeS004G023082P07AtanRatio) = N3.frac (87221302776) 1099511627776 := root129_rup_cert (87221302776 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P07AtanUp = N3.frac (10902662847) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87221302776 : Int) * 137438953472 = (10902662847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082P07AtanRatio) = q11EdgeS004G023082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082P07AtanH0 : Rat := ((1785759607915704256228801960985216428745719457804620491389268641096256963029400674116184647517190191838806517574477477690193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G023082P07AtanH1 : Rat := ((491558362074533306345329529638915484920505260670173889939998687188542736098097122718963692414642431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G023082P07AtanH2 : Rat := ((1218948179040340312764684670563183044465609888991038807194784983623386507893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G023082P07AtanH3 : Rat := ((143984141489323794938093221889586725235740806243999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G023082P07AtanH4 : Rat := ((13229716014841006917462311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G023082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P07AtanP1 : Rat := ((7607555657768222700625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G023082P07AtanP2 : Rat := ((57874903086041295553541238489005568375390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G023082P07AtanP3 : Rat := ((440286546415001030071120386060235698513034300911521304726806640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G023082P07AtanP4 : Rat := ((3349504407218672275714165508633962969774867456370200665659946494326335740918121337890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G023082P07AtanP5 : Rat := ((25481541203856007228607231690818538160650322721371014685850631506376090663667319240830812157211399078369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G023082P07AtanP6 : Rat := ((193852242954048856405137313217386414231451439820431108596462489877914568209117151133179746960243023687656765164966642856597900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G023082P07AtanH6_exact : hsum (-q11EdgeS004G023082P07AtanDown ^ 2) 6 0 = q11EdgeS004G023082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge8 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (-7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082P07AtanH5_exact : hsum (-q11EdgeS004G023082P07AtanDown ^ 2) 5 1 = q11EdgeS004G023082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge8 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (-7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7607555657768222700625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH6)) = q11EdgeS004G023082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P07AtanDown ^ 2) 5 0 q11EdgeS004G023082P07AtanH6 q11EdgeS004G023082P07AtanH5 q11EdgeS004G023082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3613e58ae5e84c2a : q11EdgeS004G023082P07AtanH4 = N3.frac (13229716014841006917462311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanH4_exact : hsum (-q11EdgeS004G023082P07AtanDown ^ 2) 4 2 = q11EdgeS004G023082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge8 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (-7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P07AtanH4 = N3.frac (13229716014841006917462311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3613e58ae5e84c2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7607555657768222700625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7607555657768222700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH5) = N3.frac (-7607555657768222700625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7607555657768222700625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229716014841006917462311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH5)) = N3.frac (13229716014841006917462311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229716014841006917462311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229716014841006917462311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH5)) = q11EdgeS004G023082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P07AtanDown ^ 2) 4 1 q11EdgeS004G023082P07AtanH5 q11EdgeS004G023082P07AtanH4 q11EdgeS004G023082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4fe0818088ce4e9 : q11EdgeS004G023082P07AtanH3 = N3.frac (143984141489323794938093221889586725235740806243999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanH3_exact : hsum (-q11EdgeS004G023082P07AtanDown ^ 2) 3 3 = q11EdgeS004G023082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge8 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (-7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P07AtanH3 = N3.frac (143984141489323794938093221889586725235740806243999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4fe0818088ce4e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P07AtanH4 = N3.frac (13229716014841006917462311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3613e58ae5e84c2a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7607555657768222700625 : Int) * (13229716014841006917462311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-100645800919370566295939507046470530028073644375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH4) = N3.frac (-100645800919370566295939507046470530028073644375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-100645800919370566295939507046470530028073644375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143984141489323794938093221889586725235740806243999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH4)) = N3.frac (143984141489323794938093221889586725235740806243999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143984141489323794938093221889586725235740806243999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143984141489323794938093221889586725235740806243999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH4)) = q11EdgeS004G023082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P07AtanDown ^ 2) 3 2 q11EdgeS004G023082P07AtanH4 q11EdgeS004G023082P07AtanH3 q11EdgeS004G023082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_604e5516b2e1fbbb : q11EdgeS004G023082P07AtanH2 = N3.frac (1218948179040340312764684670563183044465609888991038807194784983623386507893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanH2_exact : hsum (-q11EdgeS004G023082P07AtanDown ^ 2) 2 4 = q11EdgeS004G023082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge8 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (-7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P07AtanH2 = N3.frac (1218948179040340312764684670563183044465609888991038807194784983623386507893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_604e5516b2e1fbbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P07AtanH3 = N3.frac (143984141489323794938093221889586725235740806243999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4fe0818088ce4e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7607555657768222700625 : Int) * (143984141489323794938093221889586725235740806243999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1095367370216005527308099490331897400567290308753026156697622774479799375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH3) = N3.frac (-1095367370216005527308099490331897400567290308753026156697622774479799375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1095367370216005527308099490331897400567290308753026156697622774479799375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218948179040340312764684670563183044465609888991038807194784983623386507893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH3)) = N3.frac (1218948179040340312764684670563183044465609888991038807194784983623386507893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218948179040340312764684670563183044465609888991038807194784983623386507893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218948179040340312764684670563183044465609888991038807194784983623386507893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH3)) = q11EdgeS004G023082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P07AtanDown ^ 2) 2 3 q11EdgeS004G023082P07AtanH3 q11EdgeS004G023082P07AtanH2 q11EdgeS004G023082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1dcbf31c9012b8e : q11EdgeS004G023082P07AtanH1 = N3.frac (491558362074533306345329529638915484920505260670173889939998687188542736098097122718963692414642431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanH1_exact : hsum (-q11EdgeS004G023082P07AtanDown ^ 2) 1 5 = q11EdgeS004G023082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge8 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (-7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P07AtanH1 = N3.frac (491558362074533306345329529638915484920505260670173889939998687188542736098097122718963692414642431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1dcbf31c9012b8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P07AtanH2 = N3.frac (1218948179040340312764684670563183044465609888991038807194784983623386507893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_604e5516b2e1fbbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7607555657768222700625 : Int) * (1218948179040340312764684670563183044465609888991038807194784983623386507893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1854643223196922687920484486251053552719483994212899917767924218390020557230844336340549667706625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH2) = N3.frac (-1854643223196922687920484486251053552719483994212899917767924218390020557230844336340549667706625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1854643223196922687920484486251053552719483994212899917767924218390020557230844336340549667706625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491558362074533306345329529638915484920505260670173889939998687188542736098097122718963692414642431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH2)) = N3.frac (491558362074533306345329529638915484920505260670173889939998687188542736098097122718963692414642431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491558362074533306345329529638915484920505260670173889939998687188542736098097122718963692414642431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491558362074533306345329529638915484920505260670173889939998687188542736098097122718963692414642431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH2)) = q11EdgeS004G023082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P07AtanDown ^ 2) 1 4 q11EdgeS004G023082P07AtanH2 q11EdgeS004G023082P07AtanH1 q11EdgeS004G023082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3dda50202d7d48bb : q11EdgeS004G023082P07AtanH0 = N3.frac (1785759607915704256228801960985216428745719457804620491389268641096256963029400674116184647517190191838806517574477477690193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanH0_exact : hsum (-q11EdgeS004G023082P07AtanDown ^ 2) 0 6 = q11EdgeS004G023082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge8 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (-7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P07AtanH0 = N3.frac (1785759607915704256228801960985216428745719457804620491389268641096256963029400674116184647517190191838806517574477477690193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3dda50202d7d48bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P07AtanH1 = N3.frac (491558362074533306345329529638915484920505260670173889939998687188542736098097122718963692414642431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1dcbf31c9012b8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7607555657768222700625 : Int) * (491558362074533306345329529638915484920505260670173889939998687188542736098097122718963692414642431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3739557598523396402750025212870800164766656626031403002378292986411839028270273762159582305945325346274380602636535219375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH1) = N3.frac (-3739557598523396402750025212870800164766656626031403002378292986411839028270273762159582305945325346274380602636535219375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3739557598523396402750025212870800164766656626031403002378292986411839028270273762159582305945325346274380602636535219375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785759607915704256228801960985216428745719457804620491389268641096256963029400674116184647517190191838806517574477477690193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH1)) = N3.frac (1785759607915704256228801960985216428745719457804620491389268641096256963029400674116184647517190191838806517574477477690193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785759607915704256228801960985216428745719457804620491389268641096256963029400674116184647517190191838806517574477477690193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785759607915704256228801960985216428745719457804620491389268641096256963029400674116184647517190191838806517574477477690193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P07AtanDown ^ 2)) * q11EdgeS004G023082P07AtanH1)) = q11EdgeS004G023082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P07AtanDown ^ 2) 0 5 q11EdgeS004G023082P07AtanH1 q11EdgeS004G023082P07AtanH0 q11EdgeS004G023082P07AtanH1_exact hBridge33
theorem q11EdgeS004G023082P07AtanP0_exact : (q11EdgeS004G023082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_24a65a916426dc09 : q11EdgeS004G023082P07AtanP1 = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanP1_exact : (q11EdgeS004G023082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G023082P07AtanP1 = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24a65a916426dc09
  have hBridge2 : q11EdgeS004G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge10 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7607555657768222700625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P07AtanP0 * (q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7607555657768222700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7607555657768222700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P07AtanP0 * (q11EdgeS004G023082P07AtanDown ^ 2)) = q11EdgeS004G023082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07AtanDown ^ 2) 0 q11EdgeS004G023082P07AtanP0 q11EdgeS004G023082P07AtanP1 q11EdgeS004G023082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_25a5a55e90d63d44 : q11EdgeS004G023082P07AtanP2 = N3.frac (57874903086041295553541238489005568375390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanP2_exact : (q11EdgeS004G023082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G023082P07AtanP2 = N3.frac (57874903086041295553541238489005568375390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_25a5a55e90d63d44
  have hBridge2 : q11EdgeS004G023082P07AtanP1 = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24a65a916426dc09
  have hBridge3 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge10 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7607555657768222700625 : Int) * (7607555657768222700625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (57874903086041295553541238489005568375390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P07AtanP1 * (q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (57874903086041295553541238489005568375390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57874903086041295553541238489005568375390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (57874903086041295553541238489005568375390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P07AtanP1 * (q11EdgeS004G023082P07AtanDown ^ 2)) = q11EdgeS004G023082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07AtanDown ^ 2) 1 q11EdgeS004G023082P07AtanP1 q11EdgeS004G023082P07AtanP2 q11EdgeS004G023082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ff74ccef42f7fb9 : q11EdgeS004G023082P07AtanP3 = N3.frac (440286546415001030071120386060235698513034300911521304726806640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanP3_exact : (q11EdgeS004G023082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G023082P07AtanP3 = N3.frac (440286546415001030071120386060235698513034300911521304726806640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ff74ccef42f7fb9
  have hBridge2 : q11EdgeS004G023082P07AtanP2 = N3.frac (57874903086041295553541238489005568375390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_25a5a55e90d63d44
  have hBridge3 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge10 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57874903086041295553541238489005568375390625 : Int) * (7607555657768222700625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (440286546415001030071120386060235698513034300911521304726806640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P07AtanP2 * (q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (440286546415001030071120386060235698513034300911521304726806640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (440286546415001030071120386060235698513034300911521304726806640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (440286546415001030071120386060235698513034300911521304726806640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P07AtanP2 * (q11EdgeS004G023082P07AtanDown ^ 2)) = q11EdgeS004G023082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07AtanDown ^ 2) 2 q11EdgeS004G023082P07AtanP2 q11EdgeS004G023082P07AtanP3 q11EdgeS004G023082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9dc6923d4dbac0a7 : q11EdgeS004G023082P07AtanP4 = N3.frac (3349504407218672275714165508633962969774867456370200665659946494326335740918121337890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanP4_exact : (q11EdgeS004G023082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G023082P07AtanP4 = N3.frac (3349504407218672275714165508633962969774867456370200665659946494326335740918121337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9dc6923d4dbac0a7
  have hBridge2 : q11EdgeS004G023082P07AtanP3 = N3.frac (440286546415001030071120386060235698513034300911521304726806640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ff74ccef42f7fb9
  have hBridge3 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge10 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (440286546415001030071120386060235698513034300911521304726806640625 : Int) * (7607555657768222700625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3349504407218672275714165508633962969774867456370200665659946494326335740918121337890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P07AtanP3 * (q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (3349504407218672275714165508633962969774867456370200665659946494326335740918121337890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3349504407218672275714165508633962969774867456370200665659946494326335740918121337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3349504407218672275714165508633962969774867456370200665659946494326335740918121337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P07AtanP3 * (q11EdgeS004G023082P07AtanDown ^ 2)) = q11EdgeS004G023082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07AtanDown ^ 2) 3 q11EdgeS004G023082P07AtanP3 q11EdgeS004G023082P07AtanP4 q11EdgeS004G023082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_938b3db0d34f668b : q11EdgeS004G023082P07AtanP5 = N3.frac (25481541203856007228607231690818538160650322721371014685850631506376090663667319240830812157211399078369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanP5_exact : (q11EdgeS004G023082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G023082P07AtanP5 = N3.frac (25481541203856007228607231690818538160650322721371014685850631506376090663667319240830812157211399078369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_938b3db0d34f668b
  have hBridge2 : q11EdgeS004G023082P07AtanP4 = N3.frac (3349504407218672275714165508633962969774867456370200665659946494326335740918121337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9dc6923d4dbac0a7
  have hBridge3 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge10 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3349504407218672275714165508633962969774867456370200665659946494326335740918121337890625 : Int) * (7607555657768222700625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25481541203856007228607231690818538160650322721371014685850631506376090663667319240830812157211399078369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P07AtanP4 * (q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (25481541203856007228607231690818538160650322721371014685850631506376090663667319240830812157211399078369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25481541203856007228607231690818538160650322721371014685850631506376090663667319240830812157211399078369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25481541203856007228607231690818538160650322721371014685850631506376090663667319240830812157211399078369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P07AtanP4 * (q11EdgeS004G023082P07AtanDown ^ 2)) = q11EdgeS004G023082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07AtanDown ^ 2) 4 q11EdgeS004G023082P07AtanP4 q11EdgeS004G023082P07AtanP5 q11EdgeS004G023082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f9e6f4bfa8e4a6e8 : q11EdgeS004G023082P07AtanP6 = N3.frac (193852242954048856405137313217386414231451439820431108596462489877914568209117151133179746960243023687656765164966642856597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanP6_exact : (q11EdgeS004G023082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G023082P07AtanP6 = N3.frac (193852242954048856405137313217386414231451439820431108596462489877914568209117151133179746960243023687656765164966642856597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f9e6f4bfa8e4a6e8
  have hBridge2 : q11EdgeS004G023082P07AtanP5 = N3.frac (25481541203856007228607231690818538160650322721371014685850631506376090663667319240830812157211399078369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_938b3db0d34f668b
  have hBridge3 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87221302775 : Int) * (87221302775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7607555657768222700625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P07AtanDown ^ 2) = (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanDown) := pow_two q11EdgeS004G023082P07AtanDown
  have hBridge10 : (q11EdgeS004G023082P07AtanDown ^ 2) = N3.frac (7607555657768222700625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25481541203856007228607231690818538160650322721371014685850631506376090663667319240830812157211399078369140625 : Int) * (7607555657768222700625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (193852242954048856405137313217386414231451439820431108596462489877914568209117151133179746960243023687656765164966642856597900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P07AtanP5 * (q11EdgeS004G023082P07AtanDown ^ 2)) = N3.frac (193852242954048856405137313217386414231451439820431108596462489877914568209117151133179746960243023687656765164966642856597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193852242954048856405137313217386414231451439820431108596462489877914568209117151133179746960243023687656765164966642856597900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (193852242954048856405137313217386414231451439820431108596462489877914568209117151133179746960243023687656765164966642856597900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P07AtanP5 * (q11EdgeS004G023082P07AtanDown ^ 2)) = q11EdgeS004G023082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P07AtanDown ^ 2) 5 q11EdgeS004G023082P07AtanP5 q11EdgeS004G023082P07AtanP6 q11EdgeS004G023082P07AtanP5_exact hBridge19
def q11EdgeS004G023082P07AtanSeries : QI := ⟨((2447871241252208925916274290706069421047178000426649425608892776864428923356705085441034979779509334329242985395999812826210762371542497144134034501473706273725 : Rat) / (9009 * 2 ^ 520)), ((2447871241280356193156685427545209514292195590641522722527176460456027602856701330171706588455197615463752535062500800303017711288141395631326433055338601813059 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G023082P07AtanShifted : QI := ⟨((10655652089137592884022409303207688207311955154001172115455600113925654789630132386616394381547702352112886849765656588279211868604277027124034015711669256254551001561914544609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10655652089151014546959255854101089555762689083808995026081760666380171295213234424705466078756728222827692271388820054503740267190198230743142508824619399668756428593640107551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G023082P07AtanPositive : QI := ⟨((12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G023082P07AtanValue : QI := ⟨((466266420081 : Rat) / 549755813888), ((233133210041 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_874703fbd2fb259b : q11EdgeS004G023082P07AtanSeries.lo = N3.frac (2447871241252208925916274290706069421047178000426649425608892776864428923356705085441034979779509334329242985395999812826210762371542497144134034501473706273725) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d67d82029c5b22e5 : q11EdgeS004G023082P07AtanSeries.hi = N3.frac (2447871241280356193156685427545209514292195590641522722527176460456027602856701330171706588455197615463752535062500800303017711288141395631326433055338601813059) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanSeries_exact : atser q11EdgeS004G023082P07AtanRatio = q11EdgeS004G023082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082P07AtanRatio q11EdgeS004G023082P07AtanDown q11EdgeS004G023082P07AtanUp q11EdgeS004G023082P07AtanH0 q11EdgeS004G023082P07AtanP6 q11EdgeS004G023082P07AtanSeries
    q11EdgeS004G023082P07AtanDown_exact q11EdgeS004G023082P07AtanUp_exact q11EdgeS004G023082P07AtanH0_exact q11EdgeS004G023082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P07AtanDown = N3.frac (87221302775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P07AtanUp = N3.frac (10902662847) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G023082P07AtanH0 = N3.frac (1785759607915704256228801960985216428745719457804620491389268641096256963029400674116184647517190191838806517574477477690193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3dda50202d7d48bb
  have hBridge7 : q11EdgeS004G023082P07AtanP6 = N3.frac (193852242954048856405137313217386414231451439820431108596462489877914568209117151133179746960243023687656765164966642856597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f9e6f4bfa8e4a6e8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87221302775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87221302775 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G023082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (87221302775 : Int) * (1785759607915704256228801960985216428745719457804620491389268641096256963029400674116184647517190191838806517574477477690193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (155756279445380927609888515514605299430534610314385640673432680530869436491589337423876846668903497739632877264006858694034631301185575 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanH0) = N3.frac (155756279445380927609888515514605299430534610314385640673432680530869436491589337423876846668903497739632877264006858694034631301185575) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87221302775 : Int) * (193852242954048856405137313217386414231451439820431108596462489877914568209117151133179746960243023687656765164966642856597900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16908045176307955716654979661583669829852994960287513353920960123571959339350796554432505058117242656642607744730628379370616376399993896484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanP6) = N3.frac (16908045176307955716654979661583669829852994960287513353920960123571959339350796554432505058117242656642607744730628379370616376399993896484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16908045176307955716654979661583669829852994960287513353920960123571959339350796554432505058117242656642607744730628379370616376399993896484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16908045176307955716654979661583669829852994960287513353920960123571959339350796554432505058117242656642607744730628379370616376399993896484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanP6) / (13 : Rat)) = N3.frac (16908045176307955716654979661583669829852994960287513353920960123571959339350796554432505058117242656642607744730628379370616376399993896484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((155756279445380927609888515514605299430534610314385640673432680530869436491589337423876846668903497739632877264006858694034631301185575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16908045176307955716654979661583669829852994960287513353920960123571959339350796554432505058117242656642607744730628379370616376399993896484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2447871241252208925916274290706069421047178000426649425608892776864428923356705085441034979779509334329242985395999812826210762371542497144134034501473706273725 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanH0) - ((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanP6) / (13 : Rat))) = N3.frac (2447871241252208925916274290706069421047178000426649425608892776864428923356705085441034979779509334329242985395999812826210762371542497144134034501473706273725) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((155756279445380927609888515514605299430534610314385640673432680530869436491589337423876846668903497739632877264006858694034631301185575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16908045176307955716654979661583669829852994960287513353920960123571959339350796554432505058117242656642607744730628379370616376399993896484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2447871241252232360466888653532692704848988955393033601859907735357937457807436356176679319983533777781253535894321919480544959022476304818431724893014233617475 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanH0) + ((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanP6) / (13 : Rat))) = N3.frac (2447871241252232360466888653532692704848988955393033601859907735357937457807436356176679319983533777781253535894321919480544959022476304818431724893014233617475) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10902662847 : Int) * 1099511627776 - (87221302775 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G023082P07AtanUp - q11EdgeS004G023082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2447871241252232360466888653532692704848988955393033601859907735357937457807436356176679319983533777781253535894321919480544959022476304818431724893014233617475 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2447871241280356193156685427545209514292195590641522722527176460456027602856701330171706588455197615463752535062500800303017711288141395631326433055338601813059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanH0) + ((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P07AtanUp - q11EdgeS004G023082P07AtanDown)) = N3.frac (2447871241280356193156685427545209514292195590641522722527176460456027602856701330171706588455197615463752535062500800303017711288141395631326433055338601813059) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G023082P07AtanSeries.lo = N3.frac (2447871241252208925916274290706069421047178000426649425608892776864428923356705085441034979779509334329242985395999812826210762371542497144134034501473706273725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_874703fbd2fb259b
  have hBridge52 : q11EdgeS004G023082P07AtanSeries.hi = N3.frac (2447871241280356193156685427545209514292195590641522722527176460456027602856701330171706588455197615463752535062500800303017711288141395631326433055338601813059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d67d82029c5b22e5
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2447871241252208925916274290706069421047178000426649425608892776864428923356705085441034979779509334329242985395999812826210762371542497144134034501473706273725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2447871241252208925916274290706069421047178000426649425608892776864428923356705085441034979779509334329242985395999812826210762371542497144134034501473706273725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanH0) - ((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanP6) / (13 : Rat))) = q11EdgeS004G023082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2447871241280356193156685427545209514292195590641522722527176460456027602856701330171706588455197615463752535062500800303017711288141395631326433055338601813059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2447871241280356193156685427545209514292195590641522722527176460456027602856701330171706588455197615463752535062500800303017711288141395631326433055338601813059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanH0) + ((q11EdgeS004G023082P07AtanDown * q11EdgeS004G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P07AtanUp - q11EdgeS004G023082P07AtanDown)) = q11EdgeS004G023082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_86765244a9bc1155 : q11EdgeS004G023082P07AtanShifted.lo = N3.frac (10655652089137592884022409303207688207311955154001172115455600113925654789630132386616394381547702352112886849765656588279211868604277027124034015711669256254551001561914544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da9a4856ecb45c4a : q11EdgeS004G023082P07AtanShifted.hi = N3.frac (10655652089151014546959255854101089555762689083808995026081760666380171295213234424705466078756728222827692271388820054503740267190198230743142508824619399668756428593640107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanShifted_exact : atanS q11EdgeS004G023082P07AtanReduced = q11EdgeS004G023082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082P07AtanReduced q11EdgeS004G023082P07AtanRatio q11EdgeS004G023082P07AtanIndex q11EdgeS004G023082P07AtanSeries q11EdgeS004G023082P07AtanShifted
    q11EdgeS004G023082P07AtanIndex_exact q11EdgeS004G023082P07AtanRatio_exact q11EdgeS004G023082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082P07AtanSeries.lo = N3.frac (2447871241252208925916274290706069421047178000426649425608892776864428923356705085441034979779509334329242985395999812826210762371542497144134034501473706273725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_874703fbd2fb259b
  have hBridge9 : q11EdgeS004G023082P07AtanSeries.hi = N3.frac (2447871241280356193156685427545209514292195590641522722527176460456027602856701330171706588455197615463752535062500800303017711288141395631326433055338601813059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d67d82029c5b22e5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2447871241252208925916274290706069421047178000426649425608892776864428923356705085441034979779509334329242985395999812826210762371542497144134034501473706273725 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10655652089137592884022409303207688207311955154001172115455600113925654789630132386616394381547702352112886849765656588279211868604277027124034015711669256254551001561914544609 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G023082P07AtanSeries.lo) = N3.frac (10655652089137592884022409303207688207311955154001172115455600113925654789630132386616394381547702352112886849765656588279211868604277027124034015711669256254551001561914544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2447871241280356193156685427545209514292195590641522722527176460456027602856701330171706588455197615463752535062500800303017711288141395631326433055338601813059 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10655652089151014546959255854101089555762689083808995026081760666380171295213234424705466078756728222827692271388820054503740267190198230743142508824619399668756428593640107551 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G023082P07AtanSeries.hi) = N3.frac (10655652089151014546959255854101089555762689083808995026081760666380171295213234424705466078756728222827692271388820054503740267190198230743142508824619399668756428593640107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082P07AtanShifted.lo = N3.frac (10655652089137592884022409303207688207311955154001172115455600113925654789630132386616394381547702352112886849765656588279211868604277027124034015711669256254551001561914544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86765244a9bc1155
  have hBridge21 : q11EdgeS004G023082P07AtanShifted.hi = N3.frac (10655652089151014546959255854101089555762689083808995026081760666380171295213234424705466078756728222827692271388820054503740267190198230743142508824619399668756428593640107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da9a4856ecb45c4a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10655652089137592884022409303207688207311955154001172115455600113925654789630132386616394381547702352112886849765656588279211868604277027124034015711669256254551001561914544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10655652089137592884022409303207688207311955154001172115455600113925654789630132386616394381547702352112886849765656588279211868604277027124034015711669256254551001561914544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G023082P07AtanSeries.lo) = q11EdgeS004G023082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10655652089151014546959255854101089555762689083808995026081760666380171295213234424705466078756728222827692271388820054503740267190198230743142508824619399668756428593640107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10655652089151014546959255854101089555762689083808995026081760666380171295213234424705466078756728222827692271388820054503740267190198230743142508824619399668756428593640107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G023082P07AtanSeries.hi) = q11EdgeS004G023082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f9a3c317f05cc9b1 : q11EdgeS004G023082P07AtanPositive.lo = N3.frac (12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2e16125c2dd3628 : q11EdgeS004G023082P07AtanPositive.hi = N3.frac (12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P07AtanPositive_exact : atanP q11EdgeS004G023082P07AtanMagnitude = q11EdgeS004G023082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082P07AtanMagnitude q11EdgeS004G023082P07AtanReduced q11EdgeS004G023082P07AtanShifted q11EdgeS004G023082P07AtanPositive
    q11EdgeS004G023082P07AtanReduced_exact q11EdgeS004G023082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P07AtanMagnitude = N3.frac (41655708121324258547) (36731579604687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36731579604687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36731579604687499999 rfl
  have hInt7 : (1 : Int) * 36731579604687500000 < (41655708121324258547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4924128516636758546 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082P07AtanShifted.lo = N3.frac (10655652089137592884022409303207688207311955154001172115455600113925654789630132386616394381547702352112886849765656588279211868604277027124034015711669256254551001561914544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86765244a9bc1155
  have hBridge24 : q11EdgeS004G023082P07AtanShifted.hi = N3.frac (10655652089151014546959255854101089555762689083808995026081760666380171295213234424705466078756728222827692271388820054503740267190198230743142508824619399668756428593640107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da9a4856ecb45c4a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10655652089151014546959255854101089555762689083808995026081760666380171295213234424705466078756728222827692271388820054503740267190198230743142508824619399668756428593640107551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P07AtanShifted.hi) = N3.frac (12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10655652089137592884022409303207688207311955154001172115455600113925654789630132386616394381547702352112886849765656588279211868604277027124034015711669256254551001561914544609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P07AtanShifted.lo) = N3.frac (12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082P07AtanPositive.lo = N3.frac (12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9a3c317f05cc9b1
  have hBridge46 : q11EdgeS004G023082P07AtanPositive.hi = N3.frac (12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e16125c2dd3628
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P07AtanShifted.hi) = q11EdgeS004G023082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P07AtanShifted.lo) = q11EdgeS004G023082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082P07AtanValue_exact : atanI q11EdgeS004G023082P07AtanArgument = q11EdgeS004G023082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082P07AtanArgument q11EdgeS004G023082P07AtanMagnitude q11EdgeS004G023082P07AtanPositive q11EdgeS004G023082P07AtanValue
    q11EdgeS004G023082P07AtanMagnitude_exact q11EdgeS004G023082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P07AtanArgument = N3.frac (41655708121324258547) (36731579604687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36731579604687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36731579604687499999 rfl
  have hInt7 : (0 : Int) * 36731579604687500000 ≤ (41655708121324258547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41655708121324258547 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P07AtanPositive.lo = N3.frac (12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9a3c317f05cc9b1
  have hBridge10 : q11EdgeS004G023082P07AtanPositive.hi = N3.frac (12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e16125c2dd3628
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (932532840162 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38802567672901447368067400334642726163867653241271606058055339281013755855508951286340366431446641102118740707570717553563048497063665733435571127087083343018649228970819584 rfl
  have hInt13 : (12505720889309482383013712773764308901166743730122931531806021660292445858971467227903139868943159128658984554609033039906488948269533864663961263153995544474728491138505904609 : Int) * 1099511627776 < ((932532840162 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14706185425595269606106345589025277654995996443159713738169430628308020930049347581185349764450588634784050327945023622307456083613877087275282781399257108656981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G023082P07AtanPositive.lo) = N3.frac (932532840162) 1099511627776 := root129_rdn_cert (932532840162 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((932532840164 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51089118619119005107910528794844081362720011270445377779378523637306916089116222420549911889324239430305951247867972632082592435211011078911121282953595177612876039151681535 rfl
  have hInt17 : (12505720889322904046024284264624051104884849724877554044337981533228967291275706695830156739581709282036148426886606682510448192198718039982374851927500391653977509932863188511 : Int) * 1099511627776 ≤ (932532840164 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14693898874649052048366502460565076299797144085130539966448107443951727769815740310051140218992711036455863117404726367228936539675729741929807231243390596822387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G023082P07AtanPositive.hi) = N3.frac (932532840164) 1099511627776 := root129_rup_cert (932532840164 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082P07AtanValue.lo = N3.frac (466266420081) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G023082P07AtanValue.hi = N3.frac (233133210041) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (932532840162 : Int) * 549755813888 = (466266420081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082P07AtanPositive.lo) = q11EdgeS004G023082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (932532840164 : Int) * 274877906944 = (233133210041 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082P07AtanPositive.hi) = q11EdgeS004G023082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082P07 : EV := ⟨⟨((-7029152497 : Rat) / 137438953472), ((-28116609967 : Rat) / 549755813888)⟩, ⟨((215589816315 : Rat) / 1099511627776), ((107794908179 : Rat) / 549755813888)⟩, ⟨((466266420081 : Rat) / 549755813888), ((233133210041 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G023082P07AtU_exact : edge q11EdgeS004G023082P07U q11EdgeS004G023082Y = q11EdgeS004G023082P07 := by
  refine q11Edge082_exact q11EdgeS004G023082P07U q11EdgeS004G023082Y q11EdgeS004G023082P07LogArgument q11EdgeS004G023082P07AtanArgument q11EdgeS004G023082P07LogValue q11EdgeS004G023082P07AtanValue q11EdgeS004G023082P07
    q11EdgeS004G023082P07LogArgument_exact q11EdgeS004G023082P07AtanArgument_exact q11EdgeS004G023082P07LogValue_exact q11EdgeS004G023082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P07U = N3.frac (41655708121324258547) (45648901645762030625) := rfl
  have hBridge5 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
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
  have hInt17 : 0 < (45648901645762030625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45648901645762030624 rfl
  have hInt18 : (0 : Int) * 45648901645762030625 ≤ (41655708121324258547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41655708121324258547 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082P07LogValue.lo = N3.frac (215589816315) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G023082P07LogValue.hi = N3.frac (107794908179) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (215589816315 : Int) * (1099511627776 : Int) = (215589816315 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.lo) = N3.frac (215589816315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (107794908179 : Int) * (549755813888 : Int) = (107794908179 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.hi) = N3.frac (107794908179) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082P07AtanValue.lo = N3.frac (466266420081) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G023082P07AtanValue.hi = N3.frac (233133210041) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((215589816315 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-883921811461 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.lo) - (1 : Rat)) = N3.frac (-883921811461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (45648901645762030625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (50191498154718335624428912640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (41655708121324258547 : Int) * (-883921811461 : Int) * (50191498154718335624428912640000 : Int) = (-36820388980291627777026951807167 : Int) * 45648901645762030625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.lo) - (1 : Rat))) = N3.frac (-36820388980291627777026951807167) (50191498154718335624428912640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (466266420081 : Int) * (1254787453867958390610722816 : Int) = (856335106309895689586484375 : Int) * 73038242633219249 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082P07AtanValue.lo) = N3.frac (856335106309895689586484375) (1254787453867958390610722816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (50191498154718335624428912640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (50191498154718335624428912640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-36820388980291627777026951807167 : Int) * 1254787453867958390610722816 + (856335106309895689586484375 : Int) * 50191498154718335624428912640000) * (50191498154718335624428912640000 : Int) = (-2566984727895800193567576807167 : Int) * 50191498154718335624428912640000 * 1254787453867958390610722816 := rfl
  have hBridge57 : ((q11EdgeS004G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P07AtanValue.lo)) = N3.frac (-2566984727895800193567576807167) (50191498154718335624428912640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((107794908179 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-441960905709 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.hi) - (1 : Rat)) = N3.frac (-441960905709) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (45648901645762030625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (25095749077359167812214456320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (41655708121324258547 : Int) * (-441960905709 : Int) * (25095749077359167812214456320000 : Int) = (-18410194489250216163905004344823 : Int) * 45648901645762030625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.hi) - (1 : Rat))) = N3.frac (-18410194489250216163905004344823) (25095749077359167812214456320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (233133210041 : Int) * (627393726933979195305361408 : Int) = (428167553155866134283359375 : Int) * 73038242633219249 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082P07AtanValue.hi) = N3.frac (428167553155866134283359375) (627393726933979195305361408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25095749077359167812214456320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (25095749077359167812214456320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18410194489250216163905004344823 : Int) * 627393726933979195305361408 + (428167553155866134283359375 : Int) * 25095749077359167812214456320000) * (25095749077359167812214456320000 : Int) = (-1283492363015570792570629344823 : Int) * 25095749077359167812214456320000 * 627393726933979195305361408 := rfl
  have hBridge77 : ((q11EdgeS004G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P07AtanValue.hi)) = N3.frac (-1283492363015570792570629344823) (25095749077359167812214456320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (50191498154718335624428912640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-56233219976 : Int) * 50191498154718335624428912640000 ≤ (-2566984727895800193567576807167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14430543345566103955513863569408 rfl
  have hInt80 : (-2566984727895800193567576807167 : Int) * 1099511627776 < ((-56233219976 : Int)+1) * 50191498154718335624428912640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35760954809152231668915049070591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P07AtanValue.lo))) = N3.frac (-56233219976) 1099511627776 := root129_rdn_cert (-56233219976 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25095749077359167812214456320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-56233219934 : Int)-1) * 25095749077359167812214456320000 < (-1283492363015570792570629344823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3396470399733183253921610596351 rfl
  have hInt84 : (-1283492363015570792570629344823 : Int) * 1099511627776 ≤ (-56233219934 : Int) * 25095749077359167812214456320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21699278677625984558292845723648 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P07AtanValue.hi))) = N3.frac (-56233219934) 1099511627776 := root129_rup_cert (-56233219934 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082P07.g.lo = N3.frac (-7029152497) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-56233219976 : Int) * 137438953472 = (-7029152497 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P07AtanValue.lo))) = q11EdgeS004G023082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082P07.g.hi = N3.frac (-28116609967) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-56233219934 : Int) * 549755813888 = (-28116609967 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P07AtanValue.hi))) = q11EdgeS004G023082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082P07.l.lo = N3.frac (215589816315) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (215589816315 : Int) * 1099511627776 = (215589816315 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.lo) = q11EdgeS004G023082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082P07.l.hi = N3.frac (107794908179) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (107794908179 : Int) * 549755813888 = (107794908179 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P07LogValue.hi) = q11EdgeS004G023082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082P07.a.lo = N3.frac (466266420081) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (466266420081 : Int) * 549755813888 = (466266420081 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G023082P07AtanValue.lo = q11EdgeS004G023082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082P07.a.hi = N3.frac (233133210041) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (233133210041 : Int) * 274877906944 = (233133210041 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G023082P07AtanValue.hi = q11EdgeS004G023082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082P07_exact : edge (q11EdgeS004G023082X - pinnedEdge 7) q11EdgeS004G023082Y = q11EdgeS004G023082P07 := by
  rw [q11EdgeS004G023082P07U_exact]
  exact q11EdgeS004G023082P07AtU_exact

end Li2Lean.P0.Q11Data
end
