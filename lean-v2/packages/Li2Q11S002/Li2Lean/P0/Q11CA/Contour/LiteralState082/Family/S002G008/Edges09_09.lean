/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G008.Coordinates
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
def q11EdgeS002G008082F00U : Rat := ((14540083354933297789101 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082F00LogArgument : Rat := ((212019940515087974912658450212648814674388201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082F00AtanArgument : Rat := ((4846694451644432596367 : Rat) / 259468804950000000000)
theorem q11EdgeS002G008082F00U_exact : q11EdgeS002G008082X + frequencyEdge 0 = q11EdgeS002G008082F00U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 2 + (1 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (14540083354933297789101 : Int) * 5023108504669233245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G008082X + frequencyEdge 0) = N3.frac (14540083354933297789101) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082F00U = N3.frac (14540083354933297789101) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14540083354933297789101 : Int) * 5023108504669233245000 = (14540083354933297789101 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X + frequencyEdge 0) = q11EdgeS002G008082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082F00LogArgument_exact : q11EdgeS002G008082F00U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082F00LogArgument := by
  have hBridge1 : q11EdgeS002G008082F00U = N3.frac (14540083354933297789101) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14540083354933297789101 : Int) * (14540083354933297789101 : Int) * (25231619049680380424685904096213230025000000 : Int) = (211414023968408344612135950212648814674388201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082F00U * q11EdgeS002G008082F00U) = N3.frac (211414023968408344612135950212648814674388201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00U ^ 2) = (q11EdgeS002G008082F00U * q11EdgeS002G008082F00U) := pow_two q11EdgeS002G008082F00U
  have hBridge8 : (q11EdgeS002G008082F00U ^ 2) = N3.frac (211414023968408344612135950212648814674388201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211414023968408344612135950212648814674388201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (212019940515087974912658450212648814674388201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082F00U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (212019940515087974912658450212648814674388201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082F00LogArgument = N3.frac (212019940515087974912658450212648814674388201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212019940515087974912658450212648814674388201 : Int) * 25231619049680380424685904096213230025000000 = (212019940515087974912658450212648814674388201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082F00U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082F00AtanArgument_exact : q11EdgeS002G008082F00U / q11EdgeS002G008082Y = q11EdgeS002G008082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G008082F00U = N3.frac (14540083354933297789101) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14540083354933297789101 : Int) * 1004621700933846649 * (259468804950000000000 : Int) = (4846694451644432596367 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082F00U / q11EdgeS002G008082Y) = N3.frac (4846694451644432596367) (259468804950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082F00AtanArgument = N3.frac (4846694451644432596367) (259468804950000000000) := rfl
  have hInt10 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4846694451644432596367 : Int) * 259468804950000000000 = (4846694451644432596367 : Int) * 259468804950000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082F00U / q11EdgeS002G008082Y) = q11EdgeS002G008082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082F00LogK : Int := 3
def q11EdgeS002G008082F00LogDown : Rat := ((36090379647 : Rat) / 34359738368)
def q11EdgeS002G008082F00LogUp : Rat := ((1154892148705 : Rat) / 1099511627776)
def q11EdgeS002G008082F00LogY : Rat := ((1730641279 : Rat) / 70450118015)
theorem q11EdgeS002G008082F00LogK_exact : logRed q11EdgeS002G008082F00LogArgument = q11EdgeS002G008082F00LogK := by
  have hBridge1 : q11EdgeS002G008082F00LogArgument = N3.frac (212019940515087974912658450212648814674388201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (793559504684038081797643524583498106851801 : Int) * 212019940515087974912658450212648814674388201 + (-6668237921911068591277717105502811591555434 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082F00LogArgument.num = (212019940515087974912658450212648814674388201 : Int) ∧ q11EdgeS002G008082F00LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (793559504684038081797643524583498106851801) (-6668237921911068591277717105502811591555434) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212019940515087974912658450212648814674388201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212019940515087974912658450212648814674388201 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212019940515087974912658450212648814674388201 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201852952397443043397487232769705840200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212019940515087974912658450212648814674388201 : Int) * 1 * (201852952397443043397487232769705840200000000 : Int) = (212019940515087974912658450212648814674388201 : Int) * 25231619049680380424685904096213230025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082F00LogArgument / pow2z (3 : Int)) = N3.frac (212019940515087974912658450212648814674388201) (201852952397443043397487232769705840200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (201852952397443043397487232769705840200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201852952397443043397487232769705840199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212019940515087974912658450212648814674388201 : Int) * 3 ≤ (4 : Int) * 201852952397443043397487232769705840200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171351988044508248851973580440876916776835397 rfl
  have hBridge42 : (q11EdgeS002G008082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (201852952397443043397487232769705840200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201852952397443043397487232769705840199999999 rfl
  have hInt45 : (2 : Int) * 201852952397443043397487232769705840200000000 ≤ (212019940515087974912658450212648814674388201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232353916750377837943000885098534763623164603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G008082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G008082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212019940515087974912658450212648814674388201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G008082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G008082F00LogDown_exact : rdn (q11EdgeS002G008082F00LogArgument / pow2z q11EdgeS002G008082F00LogK) = q11EdgeS002G008082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F00LogArgument = N3.frac (212019940515087974912658450212648814674388201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201852952397443043397487232769705840200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212019940515087974912658450212648814674388201 : Int) * 1 * (201852952397443043397487232769705840200000000 : Int) = (212019940515087974912658450212648814674388201 : Int) * 25231619049680380424685904096213230025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F00LogArgument / pow2z q11EdgeS002G008082F00LogK) = N3.frac (212019940515087974912658450212648814674388201) (201852952397443043397487232769705840200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201852952397443043397487232769705840200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1154892148704 : Int) * 201852952397443043397487232769705840200000000 ≤ (212019940515087974912658450212648814674388201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185846599279393413018372580677865197638270976 rfl
  have hInt18 : (212019940515087974912658450212648814674388201 : Int) * 1099511627776 < ((1154892148704 : Int)+1) * 201852952397443043397487232769705840200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16006353118049630379114652091840642561729023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082F00LogArgument / pow2z q11EdgeS002G008082F00LogK)) = N3.frac (1154892148704) 1099511627776 := root129_rdn_cert (1154892148704 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F00LogDown = N3.frac (36090379647) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154892148704 : Int) * 34359738368 = (36090379647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082F00LogArgument / pow2z q11EdgeS002G008082F00LogK)) = q11EdgeS002G008082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F00LogUp_exact : rup (q11EdgeS002G008082F00LogArgument / pow2z q11EdgeS002G008082F00LogK) = q11EdgeS002G008082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F00LogArgument = N3.frac (212019940515087974912658450212648814674388201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201852952397443043397487232769705840200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212019940515087974912658450212648814674388201 : Int) * 1 * (201852952397443043397487232769705840200000000 : Int) = (212019940515087974912658450212648814674388201 : Int) * 25231619049680380424685904096213230025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F00LogArgument / pow2z q11EdgeS002G008082F00LogK) = N3.frac (212019940515087974912658450212648814674388201) (201852952397443043397487232769705840200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201852952397443043397487232769705840200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1154892148705 : Int)-1) * 201852952397443043397487232769705840200000000 < (212019940515087974912658450212648814674388201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185846599279393413018372580677865197638270975 rfl
  have hInt18 : (212019940515087974912658450212648814674388201 : Int) * 1099511627776 ≤ (1154892148705 : Int) * 201852952397443043397487232769705840200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16006353118049630379114652091840642561729024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082F00LogArgument / pow2z q11EdgeS002G008082F00LogK)) = N3.frac (1154892148705) 1099511627776 := root129_rup_cert (1154892148705 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F00LogUp = N3.frac (1154892148705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154892148705 : Int) * 1099511627776 = (1154892148705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082F00LogArgument / pow2z q11EdgeS002G008082F00LogK)) = q11EdgeS002G008082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F00LogY_exact : logCoordinate q11EdgeS002G008082F00LogDown = q11EdgeS002G008082F00LogY := by
  have hBridge1 : q11EdgeS002G008082F00LogDown = N3.frac (36090379647) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((36090379647 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (1730641279 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082F00LogDown - (1 : Rat)) = N3.frac (1730641279) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((36090379647 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (70450118015 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082F00LogDown + (1 : Rat)) = N3.frac (70450118015) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1730641279 : Int) * 34359738368 * (70450118015 : Int) = (1730641279 : Int) * 34359738368 * (70450118015 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082F00LogDown - (1 : Rat)) / (q11EdgeS002G008082F00LogDown + (1 : Rat))) = N3.frac (1730641279) (70450118015) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082F00LogDown = ((q11EdgeS002G008082F00LogDown - (1 : Rat)) / (q11EdgeS002G008082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082F00LogDown = N3.frac (1730641279) (70450118015) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt23 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1730641279 : Int) * 70450118015 = (1730641279 : Int) * 70450118015 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082F00LogDown = q11EdgeS002G008082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082F00LogH0 : Rat := ((2087554715272423556308594823329733995771340521437233719377867590674485762696862696333691249771423606042497156988 : Rat) / 2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125)
def q11EdgeS002G008082F00LogH1 : Rat := ((140224231093839520596131371501025997412011049141862625301312171089275741256312183425004743 : Rat) / 420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125)
def q11EdgeS002G008082F00LogH2 : Rat := ((16952776171069982520265486894133919280925146268048849824574729390048 : Rat) / 84727342406330752585250653445385338891591555594799684393140681203125)
def q11EdgeS002G008082F00LogH3 : Rat := ((2439866070967972800774923898379946191336625903 : Rat) / 17071046072246121864306986955696571237184083125)
def q11EdgeS002G008082F00LogH4 : Rat := ((54622366484730911745044 : Rat) / 491358693704415326482275)
def q11EdgeS002G008082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F00LogP1 : Rat := ((2995119236578755841 : Rat) / 4963219128327427540225)
def q11EdgeS002G008082F00LogP2 : Rat := ((8970739241324109200987873275491617281 : Rat) / 24633544115795269645464627641697793993050625)
def q11EdgeS002G008082F00LogP3 : Rat := ((26868433668021753312447606224348844903431692963915288321 : Rat) / 122261677354012629993146686068377112397679012402308346887648890625)
def q11EdgeS002G008082F00LogP4 : Rat := ((80474162535832254336447188289340707053458676417732707172097818100977832961 : Rat) / 606811495704831753015379083176619478196545411229346409656833331031388785690793812890625)
def q11EdgeS002G008082F00LogP5 : Rat := ((241029712258636615849533678536934674864137694316109910986397097720461902360382386433701075201 : Rat) / 3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625)
def q11EdgeS002G008082F00LogP6 : Rat := ((721912727772884889089116046335204174740451772111924231099326793098494586415900201132206522150421322956558999041 : Rat) / 14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625)
theorem q11EdgeS002G008082F00LogH6_exact : hsum (q11EdgeS002G008082F00LogY ^ 2) 6 0 = q11EdgeS002G008082F00LogH6 := by
  have hBridge1 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt2 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge6 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge8 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082F00LogH5_exact : hsum (q11EdgeS002G008082F00LogY ^ 2) 5 1 = q11EdgeS002G008082F00LogH5 := by
  have hBridge1 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt2 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge6 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge8 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2995119236578755841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4963219128327427540225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH6)) = q11EdgeS002G008082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 5 0 q11EdgeS002G008082F00LogH6 q11EdgeS002G008082F00LogH5 q11EdgeS002G008082F00LogH6_exact hBridge32
theorem q11EdgeS002G008082F00LogH4_exact : hsum (q11EdgeS002G008082F00LogY ^ 2) 4 2 = q11EdgeS002G008082F00LogH4 := by
  have hBridge1 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt2 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge6 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge8 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F00LogH4 = N3.frac (54622366484730911745044) (491358693704415326482275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54595410411601702942475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2995119236578755841 : Int) * (1 : Int) * (54595410411601702942475 : Int) = (2995119236578755841 : Int) * 4963219128327427540225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH5) = N3.frac (2995119236578755841) (54595410411601702942475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54595410411601702942475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491358693704415326482275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54595410411601702942475 + (2995119236578755841 : Int) * 9) * (491358693704415326482275 : Int) = (54622366484730911745044 : Int) * 9 * 54595410411601702942475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH5)) = N3.frac (54622366484730911745044) (491358693704415326482275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491358693704415326482275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491358693704415326482275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54622366484730911745044 : Int) * 491358693704415326482275 = (54622366484730911745044 : Int) * 491358693704415326482275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH5)) = q11EdgeS002G008082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 4 1 q11EdgeS002G008082F00LogH5 q11EdgeS002G008082F00LogH4 q11EdgeS002G008082F00LogH5_exact hBridge32
theorem q11EdgeS002G008082F00LogH3_exact : hsum (q11EdgeS002G008082F00LogY ^ 2) 3 3 = q11EdgeS002G008082F00LogH3 := by
  have hBridge1 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt2 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge6 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge8 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F00LogH3 = N3.frac (2439866070967972800774923898379946191336625903) (17071046072246121864306986955696571237184083125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F00LogH4 = N3.frac (54622366484730911745044) (491358693704415326482275) := rfl
  have hInt19 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491358693704415326482275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2438720867463731694900998136528081605312011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2995119236578755841 : Int) * (54622366484730911745044 : Int) * (2438720867463731694900998136528081605312011875 : Int) = (163600500605872267703680264552083717802004 : Int) * 4963219128327427540225 * 491358693704415326482275 := rfl
  have hBridge23 : ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH4) = N3.frac (163600500605872267703680264552083717802004) (2438720867463731694900998136528081605312011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2438720867463731694900998136528081605312011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17071046072246121864306986955696571237184083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2438720867463731694900998136528081605312011875 + (163600500605872267703680264552083717802004 : Int) * 7) * (17071046072246121864306986955696571237184083125 : Int) = (2439866070967972800774923898379946191336625903 : Int) * 7 * 2438720867463731694900998136528081605312011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH4)) = N3.frac (2439866070967972800774923898379946191336625903) (17071046072246121864306986955696571237184083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17071046072246121864306986955696571237184083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17071046072246121864306986955696571237184083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2439866070967972800774923898379946191336625903 : Int) * 17071046072246121864306986955696571237184083125 = (2439866070967972800774923898379946191336625903 : Int) * 17071046072246121864306986955696571237184083125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH4)) = q11EdgeS002G008082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 3 2 q11EdgeS002G008082F00LogH4 q11EdgeS002G008082F00LogH3 q11EdgeS002G008082F00LogH4_exact hBridge32
theorem q11EdgeS002G008082F00LogH2_exact : hsum (q11EdgeS002G008082F00LogY ^ 2) 2 4 = q11EdgeS002G008082F00LogH2 := by
  have hBridge1 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt2 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge6 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge8 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F00LogH2 = N3.frac (16952776171069982520265486894133919280925146268048849824574729390048) (84727342406330752585250653445385338891591555594799684393140681203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F00LogH3 = N3.frac (2439866070967972800774923898379946191336625903) (17071046072246121864306986955696571237184083125) := rfl
  have hInt19 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17071046072246121864306986955696571237184083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84727342406330752585250653445385338891591555594799684393140681203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2995119236578755841 : Int) * (2439866070967972800774923898379946191336625903 : Int) * (84727342406330752585250653445385338891591555594799684393140681203125 : Int) = (7307689803832003215356205056851502606835149088912945946593149423 : Int) * 4963219128327427540225 * 17071046072246121864306986955696571237184083125 := rfl
  have hBridge23 : ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH3) = N3.frac (7307689803832003215356205056851502606835149088912945946593149423) (84727342406330752585250653445385338891591555594799684393140681203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84727342406330752585250653445385338891591555594799684393140681203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84727342406330752585250653445385338891591555594799684393140681203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84727342406330752585250653445385338891591555594799684393140681203125 + (7307689803832003215356205056851502606835149088912945946593149423 : Int) * 5) * (84727342406330752585250653445385338891591555594799684393140681203125 : Int) = (16952776171069982520265486894133919280925146268048849824574729390048 : Int) * 5 * 84727342406330752585250653445385338891591555594799684393140681203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH3)) = N3.frac (16952776171069982520265486894133919280925146268048849824574729390048) (84727342406330752585250653445385338891591555594799684393140681203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84727342406330752585250653445385338891591555594799684393140681203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84727342406330752585250653445385338891591555594799684393140681203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16952776171069982520265486894133919280925146268048849824574729390048 : Int) * 84727342406330752585250653445385338891591555594799684393140681203125 = (16952776171069982520265486894133919280925146268048849824574729390048 : Int) * 84727342406330752585250653445385338891591555594799684393140681203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH3)) = q11EdgeS002G008082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 2 3 q11EdgeS002G008082F00LogH3 q11EdgeS002G008082F00LogH2 q11EdgeS002G008082F00LogH3_exact hBridge32
theorem q11EdgeS002G008082F00LogH1_exact : hsum (q11EdgeS002G008082F00LogY ^ 2) 1 5 = q11EdgeS002G008082F00LogH1 := by
  have hBridge1 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt2 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge6 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge8 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F00LogH1 = N3.frac (140224231093839520596131371501025997412011049141862625301312171089275741256312183425004743) (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F00LogH2 = N3.frac (16952776171069982520265486894133919280925146268048849824574729390048) (84727342406330752585250653445385338891591555594799684393140681203125) := rfl
  have hInt19 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84727342406330752585250653445385338891591555594799684393140681203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2995119236578755841 : Int) * (16952776171069982520265486894133919280925146268048849824574729390048 : Int) * (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 : Int) = (50775586023385649578803287226897948609059147883604670583671621024931761738812647270368 : Int) * 4963219128327427540225 * 84727342406330752585250653445385338891591555594799684393140681203125 := rfl
  have hBridge23 : ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH2) = N3.frac (50775586023385649578803287226897948609059147883604670583671621024931761738812647270368) (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 + (50775586023385649578803287226897948609059147883604670583671621024931761738812647270368 : Int) * 3) * (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 : Int) = (140224231093839520596131371501025997412011049141862625301312171089275741256312183425004743 : Int) * 3 * 420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH2)) = N3.frac (140224231093839520596131371501025997412011049141862625301312171089275741256312183425004743) (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140224231093839520596131371501025997412011049141862625301312171089275741256312183425004743 : Int) * 420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 = (140224231093839520596131371501025997412011049141862625301312171089275741256312183425004743 : Int) * 420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH2)) = q11EdgeS002G008082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 1 4 q11EdgeS002G008082F00LogH2 q11EdgeS002G008082F00LogH1 q11EdgeS002G008082F00LogH2_exact hBridge32
theorem q11EdgeS002G008082F00LogH0_exact : hsum (q11EdgeS002G008082F00LogY ^ 2) 0 6 = q11EdgeS002G008082F00LogH0 := by
  have hBridge1 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt2 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge6 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge8 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F00LogH0 = N3.frac (2087554715272423556308594823329733995771340521437233719377867590674485762696862696333691249771423606042497156988) (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F00LogH1 = N3.frac (140224231093839520596131371501025997412011049141862625301312171089275741256312183425004743) (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125) := rfl
  have hInt19 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2995119236578755841 : Int) * (140224231093839520596131371501025997412011049141862625301312171089275741256312183425004743 : Int) * (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 : Int) = (419988291983623662029784699627435991844360244224386320156811411683141649927249094709087423427221228463953863 : Int) * 4963219128327427540225 * 420520366523448404839657704641397298390205969981937061892185498404752428483720112333203125 := rfl
  have hBridge23 : ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH1) = N3.frac (419988291983623662029784699627435991844360244224386320156811411683141649927249094709087423427221228463953863) (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 + (419988291983623662029784699627435991844360244224386320156811411683141649927249094709087423427221228463953863 : Int) * 1) * (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 : Int) = (2087554715272423556308594823329733995771340521437233719377867590674485762696862696333691249771423606042497156988 : Int) * 1 * 2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH1)) = N3.frac (2087554715272423556308594823329733995771340521437233719377867590674485762696862696333691249771423606042497156988) (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2087554715272423556308594823329733995771340521437233719377867590674485762696862696333691249771423606042497156988 : Int) * 2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 = (2087554715272423556308594823329733995771340521437233719377867590674485762696862696333691249771423606042497156988 : Int) * 2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F00LogY ^ 2) * q11EdgeS002G008082F00LogH1)) = q11EdgeS002G008082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 0 5 q11EdgeS002G008082F00LogH1 q11EdgeS002G008082F00LogH0 q11EdgeS002G008082F00LogH1_exact hBridge32
theorem q11EdgeS002G008082F00LogP0_exact : (q11EdgeS002G008082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F00LogP0 := by
  have hBridge1 : q11EdgeS002G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082F00LogP1_exact : (q11EdgeS002G008082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F00LogP1 := by
  have hBridge1 : q11EdgeS002G008082F00LogP1 = N3.frac (2995119236578755841) (4963219128327427540225) := rfl
  have hBridge2 : q11EdgeS002G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt4 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge8 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge10 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2995119236578755841 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 1 * 4963219128327427540225 := rfl
  have hBridge15 : (q11EdgeS002G008082F00LogP0 * (q11EdgeS002G008082F00LogY ^ 2)) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2995119236578755841 : Int) * 4963219128327427540225 = (2995119236578755841 : Int) * 4963219128327427540225 := rfl
  have hBridge19 : (q11EdgeS002G008082F00LogP0 * (q11EdgeS002G008082F00LogY ^ 2)) = q11EdgeS002G008082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 0 q11EdgeS002G008082F00LogP0 q11EdgeS002G008082F00LogP1 q11EdgeS002G008082F00LogP0_exact hBridge19
theorem q11EdgeS002G008082F00LogP2_exact : (q11EdgeS002G008082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F00LogP2 := by
  have hBridge1 : q11EdgeS002G008082F00LogP2 = N3.frac (8970739241324109200987873275491617281) (24633544115795269645464627641697793993050625) := rfl
  have hBridge2 : q11EdgeS002G008082F00LogP1 = N3.frac (2995119236578755841) (4963219128327427540225) := rfl
  have hBridge3 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt4 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge8 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge10 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge9.trans hBridge8
  have hInt11 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24633544115795269645464627641697793993050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2995119236578755841 : Int) * (2995119236578755841 : Int) * (24633544115795269645464627641697793993050625 : Int) = (8970739241324109200987873275491617281 : Int) * 4963219128327427540225 * 4963219128327427540225 := rfl
  have hBridge15 : (q11EdgeS002G008082F00LogP1 * (q11EdgeS002G008082F00LogY ^ 2)) = N3.frac (8970739241324109200987873275491617281) (24633544115795269645464627641697793993050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24633544115795269645464627641697793993050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24633544115795269645464627641697793993050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8970739241324109200987873275491617281 : Int) * 24633544115795269645464627641697793993050625 = (8970739241324109200987873275491617281 : Int) * 24633544115795269645464627641697793993050625 := rfl
  have hBridge19 : (q11EdgeS002G008082F00LogP1 * (q11EdgeS002G008082F00LogY ^ 2)) = q11EdgeS002G008082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 1 q11EdgeS002G008082F00LogP1 q11EdgeS002G008082F00LogP2 q11EdgeS002G008082F00LogP1_exact hBridge19
theorem q11EdgeS002G008082F00LogP3_exact : (q11EdgeS002G008082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F00LogP3 := by
  have hBridge1 : q11EdgeS002G008082F00LogP3 = N3.frac (26868433668021753312447606224348844903431692963915288321) (122261677354012629993146686068377112397679012402308346887648890625) := rfl
  have hBridge2 : q11EdgeS002G008082F00LogP2 = N3.frac (8970739241324109200987873275491617281) (24633544115795269645464627641697793993050625) := rfl
  have hBridge3 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt4 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge8 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge10 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge9.trans hBridge8
  have hInt11 : (24633544115795269645464627641697793993050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122261677354012629993146686068377112397679012402308346887648890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8970739241324109200987873275491617281 : Int) * (2995119236578755841 : Int) * (122261677354012629993146686068377112397679012402308346887648890625 : Int) = (26868433668021753312447606224348844903431692963915288321 : Int) * 24633544115795269645464627641697793993050625 * 4963219128327427540225 := rfl
  have hBridge15 : (q11EdgeS002G008082F00LogP2 * (q11EdgeS002G008082F00LogY ^ 2)) = N3.frac (26868433668021753312447606224348844903431692963915288321) (122261677354012629993146686068377112397679012402308346887648890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122261677354012629993146686068377112397679012402308346887648890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122261677354012629993146686068377112397679012402308346887648890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26868433668021753312447606224348844903431692963915288321 : Int) * 122261677354012629993146686068377112397679012402308346887648890625 = (26868433668021753312447606224348844903431692963915288321 : Int) * 122261677354012629993146686068377112397679012402308346887648890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F00LogP2 * (q11EdgeS002G008082F00LogY ^ 2)) = q11EdgeS002G008082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 2 q11EdgeS002G008082F00LogP2 q11EdgeS002G008082F00LogP3 q11EdgeS002G008082F00LogP2_exact hBridge19
theorem q11EdgeS002G008082F00LogP4_exact : (q11EdgeS002G008082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F00LogP4 := by
  have hBridge1 : q11EdgeS002G008082F00LogP4 = N3.frac (80474162535832254336447188289340707053458676417732707172097818100977832961) (606811495704831753015379083176619478196545411229346409656833331031388785690793812890625) := rfl
  have hBridge2 : q11EdgeS002G008082F00LogP3 = N3.frac (26868433668021753312447606224348844903431692963915288321) (122261677354012629993146686068377112397679012402308346887648890625) := rfl
  have hBridge3 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt4 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge8 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge10 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge9.trans hBridge8
  have hInt11 : (122261677354012629993146686068377112397679012402308346887648890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606811495704831753015379083176619478196545411229346409656833331031388785690793812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26868433668021753312447606224348844903431692963915288321 : Int) * (2995119236578755841 : Int) * (606811495704831753015379083176619478196545411229346409656833331031388785690793812890625 : Int) = (80474162535832254336447188289340707053458676417732707172097818100977832961 : Int) * 122261677354012629993146686068377112397679012402308346887648890625 * 4963219128327427540225 := rfl
  have hBridge15 : (q11EdgeS002G008082F00LogP3 * (q11EdgeS002G008082F00LogY ^ 2)) = N3.frac (80474162535832254336447188289340707053458676417732707172097818100977832961) (606811495704831753015379083176619478196545411229346409656833331031388785690793812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606811495704831753015379083176619478196545411229346409656833331031388785690793812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606811495704831753015379083176619478196545411229346409656833331031388785690793812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80474162535832254336447188289340707053458676417732707172097818100977832961 : Int) * 606811495704831753015379083176619478196545411229346409656833331031388785690793812890625 = (80474162535832254336447188289340707053458676417732707172097818100977832961 : Int) * 606811495704831753015379083176619478196545411229346409656833331031388785690793812890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F00LogP3 * (q11EdgeS002G008082F00LogY ^ 2)) = q11EdgeS002G008082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 3 q11EdgeS002G008082F00LogP3 q11EdgeS002G008082F00LogP4 q11EdgeS002G008082F00LogP3_exact hBridge19
theorem q11EdgeS002G008082F00LogP5_exact : (q11EdgeS002G008082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F00LogP5 := by
  have hBridge1 : q11EdgeS002G008082F00LogP5 = N3.frac (241029712258636615849533678536934674864137694316109910986397097720461902360382386433701075201) (3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625) := rfl
  have hBridge2 : q11EdgeS002G008082F00LogP4 = N3.frac (80474162535832254336447188289340707053458676417732707172097818100977832961) (606811495704831753015379083176619478196545411229346409656833331031388785690793812890625) := rfl
  have hBridge3 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt4 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge8 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge10 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge9.trans hBridge8
  have hInt11 : (606811495704831753015379083176619478196545411229346409656833331031388785690793812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80474162535832254336447188289340707053458676417732707172097818100977832961 : Int) * (2995119236578755841 : Int) * (3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625 : Int) = (241029712258636615849533678536934674864137694316109910986397097720461902360382386433701075201 : Int) * 606811495704831753015379083176619478196545411229346409656833331031388785690793812890625 * 4963219128327427540225 := rfl
  have hBridge15 : (q11EdgeS002G008082F00LogP4 * (q11EdgeS002G008082F00LogY ^ 2)) = N3.frac (241029712258636615849533678536934674864137694316109910986397097720461902360382386433701075201) (3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241029712258636615849533678536934674864137694316109910986397097720461902360382386433701075201 : Int) * 3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625 = (241029712258636615849533678536934674864137694316109910986397097720461902360382386433701075201 : Int) * 3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F00LogP4 * (q11EdgeS002G008082F00LogY ^ 2)) = q11EdgeS002G008082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 4 q11EdgeS002G008082F00LogP4 q11EdgeS002G008082F00LogP5 q11EdgeS002G008082F00LogP4_exact hBridge19
theorem q11EdgeS002G008082F00LogP6_exact : (q11EdgeS002G008082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F00LogP6 := by
  have hBridge1 : q11EdgeS002G008082F00LogP6 = N3.frac (721912727772884889089116046335204174740451772111924231099326793098494586415900201132206522150421322956558999041) (14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625) := rfl
  have hBridge2 : q11EdgeS002G008082F00LogP5 = N3.frac (241029712258636615849533678536934674864137694316109910986397097720461902360382386433701075201) (3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625) := rfl
  have hBridge3 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hInt4 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge8 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge10 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge9.trans hBridge8
  have hInt11 : (3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241029712258636615849533678536934674864137694316109910986397097720461902360382386433701075201 : Int) * (2995119236578755841 : Int) * (14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625 : Int) = (721912727772884889089116046335204174740451772111924231099326793098494586415900201132206522150421322956558999041 : Int) * 3011738422771197594006587357330601096362909323510835978438255092731316913487641338007189267457426240712890625 * 4963219128327427540225 := rfl
  have hBridge15 : (q11EdgeS002G008082F00LogP5 * (q11EdgeS002G008082F00LogY ^ 2)) = N3.frac (721912727772884889089116046335204174740451772111924231099326793098494586415900201132206522150421322956558999041) (14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (721912727772884889089116046335204174740451772111924231099326793098494586415900201132206522150421322956558999041 : Int) * 14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625 = (721912727772884889089116046335204174740451772111924231099326793098494586415900201132206522150421322956558999041 : Int) * 14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F00LogP5 * (q11EdgeS002G008082F00LogY ^ 2)) = q11EdgeS002G008082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00LogY ^ 2) 5 q11EdgeS002G008082F00LogP5 q11EdgeS002G008082F00LogP6 q11EdgeS002G008082F00LogP5_exact hBridge19
def q11EdgeS002G008082F00LogPositive : QI := ⟨((2340401096267 : Rat) / 1099511627776), ((2340401096269 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082F00LogPositive_exact : logPos q11EdgeS002G008082F00LogArgument q11EdgeS002G008082F00LogK = q11EdgeS002G008082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082F00LogArgument q11EdgeS002G008082F00LogK q11EdgeS002G008082F00LogDown q11EdgeS002G008082F00LogUp q11EdgeS002G008082F00LogY q11EdgeS002G008082F00LogH0 q11EdgeS002G008082F00LogP6 q11EdgeS002G008082F00LogPositive
    q11EdgeS002G008082F00LogDown_exact q11EdgeS002G008082F00LogUp_exact q11EdgeS002G008082F00LogY_exact q11EdgeS002G008082F00LogH0_exact q11EdgeS002G008082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F00LogDown = N3.frac (36090379647) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G008082F00LogUp = N3.frac (1154892148705) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082F00LogY = N3.frac (1730641279) (70450118015) := rfl
  have hBridge7 : q11EdgeS002G008082F00LogH0 = N3.frac (2087554715272423556308594823329733995771340521437233719377867590674485762696862696333691249771423606042497156988) (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125) := rfl
  have hBridge8 : q11EdgeS002G008082F00LogP6 = N3.frac (721912727772884889089116046335204174740451772111924231099326793098494586415900201132206522150421322956558999041) (14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (36090379647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36090379646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (70450118015 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70450118014 rfl
  have hInt15 : (0 : Int) * 70450118015 ≤ (1730641279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730641279 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G008082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1730641279 : Int) * (2087554715272423556308594823329733995771340521437233719377867590674485762696862696333691249771423606042497156988 : Int) * (147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 : Int) = (3612808362421547936919635063740149881171493351564661082326039851417540513020988946070328035295525007212179408123576107652 : Int) * 70450118015 * 2087134726980439932646565038630106559779496161193009333057710779262802621046935447238982162347996384814033203125 := rfl
  have hBridge21 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0) = N3.frac (3612808362421547936919635063740149881171493351564661082326039851417540513020988946070328035295525007212179408123576107652) (147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3612808362421547936919635063740149881171493351564661082326039851417540513020988946070328035295525007212179408123576107652 : Int) * (147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 : Int) = (7225616724843095873839270127480299762342986703129322164652079702835081026041977892140656070591050014424358816247152215304 : Int) * 1 * 147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) = N3.frac (7225616724843095873839270127480299762342986703129322164652079702835081026041977892140656070591050014424358816247152215304) (147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1053082569524918639429089342668830997031319166434666887723741338243831887575468222838104088400745556195377246220746732922332110660550537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1730641279 : Int) * (721912727772884889089116046335204174740451772111924231099326793098494586415900201132206522150421322956558999041 : Int) * (1053082569524918639429089342668830997031319166434666887723741338243831887575468222838104088400745556195377246220746732922332110660550537109375 : Int) = (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439 : Int) * 70450118015 * 14947917749416684769610166886089225482063504623281316837177215028740954871705877054208992703001727628764955820077865527793212890625 := rfl
  have hBridge31 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) = N3.frac (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439) (1053082569524918639429089342668830997031319166434666887723741338243831887575468222838104088400745556195377246220746732922332110660550537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (70450118015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1730641279 : Int) * (1730641279 : Int) * (4963219128327427540225 : Int) = (2995119236578755841 : Int) * 70450118015 * 70450118015 := rfl
  have hBridge36 : (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) = N3.frac (2995119236578755841) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G008082F00LogY ^ 2) = (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogY) := pow_two q11EdgeS002G008082F00LogY
  have hBridge38 : (q11EdgeS002G008082F00LogY ^ 2) = N3.frac (2995119236578755841) (4963219128327427540225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4963219128327427540225 - (2995119236578755841 : Int) * 1) * (4963219128327427540225 : Int) = (4960224009090848784384 : Int) * 1 * 4963219128327427540225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2)) = N3.frac (4960224009090848784384) (4963219128327427540225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1053082569524918639429089342668830997031319166434666887723741338243831887575468222838104088400745556195377246220746732922332110660550537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4963219128327427540225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1052447073130312991087634678326137579281591941984599015122291946287420439029688934479487851229803530520422311027120511601415395737600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4960224009090848784384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439 : Int) * 4963219128327427540225 * (1052447073130312991087634678326137579281591941984599015122291946287420439029688934479487851229803530520422311027120511601415395737600000000000 : Int) = (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439 : Int) * 1053082569524918639429089342668830997031319166434666887723741338243831887575468222838104088400745556195377246220746732922332110660550537109375 * (4960224009090848784384 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))) = N3.frac (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439) (1052447073130312991087634678326137579281591941984599015122291946287420439029688934479487851229803530520422311027120511601415395737600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1052447073130312991087634678326137579281591941984599015122291946287420439029688934479487851229803530520422311027120511601415395737600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (526223536565156495543817339163068789640795970992299507561145973143710219514844467239743925614901765260211155513560255800707697868800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439 : Int) * (526223536565156495543817339163068789640795970992299507561145973143710219514844467239743925614901765260211155513560255800707697868800000000000 : Int) = (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439 : Int) * 1 * 1052447073130312991087634678326137579281591941984599015122291946287420439029688934479487851229803530520422311027120511601415395737600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2)))) = N3.frac (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439) (526223536565156495543817339163068789640795970992299507561145973143710219514844467239743925614901765260211155513560255800707697868800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G008082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G008082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G008082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G008082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1154892148705 : Int) * 34359738368 - (36090379647 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS002G008082F00LogUp - q11EdgeS002G008082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1154892148704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (36090379647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1154892148704 : Int) = (1 : Int) * 1099511627776 * (36090379647 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G008082F00LogUp - q11EdgeS002G008082F00LogDown) / q11EdgeS002G008082F00LogDown) = N3.frac (1) (1154892148704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (526223536565156495543817339163068789640795970992299507561145973143710219514844467239743925614901765260211155513560255800707697868800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (275640900105558164332475749085416985049940746710252123008219319265752972126823292363675389607805686564872510030912514943227841740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7225616724843095873839270127480299762342986703129322164652079702835081026041977892140656070591050014424358816247152215304 : Int) * 526223536565156495543817339163068789640795970992299507561145973143710219514844467239743925614901765260211155513560255800707697868800000000000 - (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439 : Int) * 147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875) * (275640900105558164332475749085416985049940746710252123008219319265752972126823292363675389607805686564872510030912514943227841740800000000000 : Int) = (13545229614155370145673260703341672274367174157946241869573514785851785960636095609563523500308500550752812656073162597806143212936033441567 : Int) * 147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 * 526223536565156495543817339163068789640795970992299507561145973143710219514844467239743925614901765260211155513560255800707697868800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))))) = N3.frac (13545229614155370145673260703341672274367174157946241869573514785851785960636095609563523500308500550752812656073162597806143212936033441567) (275640900105558164332475749085416985049940746710252123008219319265752972126823292363675389607805686564872510030912514943227841740800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G008082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (275640900105558164332475749085416985049940746710252123008219319265752972126823292363675389607805686564872510030912514943227841740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2691805665093341448559333487162275244628327604592305888752141789704618868426008714489017476638727407860083105770630028742459392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13545229614155370145673260703341672274367174157946241869573514785851785960636095609563523500308500550752812656073162597806143212936033441567 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 275640900105558164332475749085416985049940746710252123008219319265752972126823292363675389607805686564872510030912514943227841740800000000000) * (2691805665093341448559333487162275244628327604592305888752141789704618868426008714489017476638727407860083105770630028742459392000000000000000000000 : Int) = (5729730155074950090210265305274323817955282644283514200865419709856800295517500680442180183105923451346103116644124049744873947827456214554795817767 : Int) * 275640900105558164332475749085416985049940746710252123008219319265752972126823292363675389607805686564872510030912514943227841740800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))))) + ((q11EdgeS002G008082F00LogK : Rat) * L2.lo)) = N3.frac (5729730155074950090210265305274323817955282644283514200865419709856800295517500680442180183105923451346103116644124049744873947827456214554795817767) (2691805665093341448559333487162275244628327604592305888752141789704618868426008714489017476638727407860083105770630028742459392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (526223536565156495543817339163068789640795970992299507561145973143710219514844467239743925614901765260211155513560255800707697868800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1157691780443344290196398146158751337209751136183058916634521140916162482932657827927436636352783883572464542129832562761556935311360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7225616724843095873839270127480299762342986703129322164652079702835081026041977892140656070591050014424358816247152215304 : Int) * 526223536565156495543817339163068789640795970992299507561145973143710219514844467239743925614901765260211155513560255800707697868800000000000 + (1249371966519244325972960939408981015698954947925597082460830497246947044009389550023799143586546988750411327539276013439 : Int) * 147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875) * (1157691780443344290196398146158751337209751136183058916634521140916162482932657827927436636352783883572464542129832562761556935311360000000000 : Int) = (56889964379452554617324931606719698586623159596773732321284163871450128197499255748053365694937016333266529387288089661287611335504154913713 : Int) * 147038887828976797851569158255864041068491156933286970706912165204802059352407925112073099245896234808941992988284716796875 * 526223536565156495543817339163068789640795970992299507561145973143710219514844467239743925614901765260211155513560255800707697868800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))))) = N3.frac (56889964379452554617324931606719698586623159596773732321284163871450128197499255748053365694937016333266529387288089661287611335504154913713) (1157691780443344290196398146158751337209751136183058916634521140916162482932657827927436636352783883572464542129832562761556935311360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1157691780443344290196398146158751337209751136183058916634521140916162482932657827927436636352783883572464542129832562761556935311360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1154892148704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (128632420049260476688488682906527926356639015131450990737169015657351386992517536436381848483642653730273838014425840306839659479040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((56889964379452554617324931606719698586623159596773732321284163871450128197499255748053365694937016333266529387288089661287611335504154913713 : Int) * 1154892148704 + (1 : Int) * 1157691780443344290196398146158751337209751136183058916634521140916162482932657827927436636352783883572464542129832562761556935311360000000000) * (128632420049260476688488682906527926356639015131450990737169015657351386992517536436381848483642653730273838014425840306839659479040000000000 : Int) = (6321107153383886529696715114664674198688496473117993258818817360138038538822522946798176960320615764723174621641170926782528979038239434857 : Int) * 1157691780443344290196398146158751337209751136183058916634521140916162482932657827927436636352783883572464542129832562761556935311360000000000 * 1154892148704 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))))) + ((q11EdgeS002G008082F00LogUp - q11EdgeS002G008082F00LogDown) / q11EdgeS002G008082F00LogDown)) = N3.frac (6321107153383886529696715114664674198688496473117993258818817360138038538822522946798176960320615764723174621641170926782528979038239434857) (128632420049260476688488682906527926356639015131450990737169015657351386992517536436381848483642653730273838014425840306839659479040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G008082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (128632420049260476688488682906527926356639015131450990737169015657351386992517536436381848483642653730273838014425840306839659479040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6280879885217796713305111470045308904132764410715380407088330842644110692994020333807707445490363951673527246798136733732405248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6321107153383886529696715114664674198688496473117993258818817360138038538822522946798176960320615764723174621641170926782528979038239434857 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 128632420049260476688488682906527926356639015131450990737169015657351386992517536436381848483642653730273838014425840306839659479040000000000) * (6280879885217796713305111470045308904132764410715380407088330842644110692994020333807707445490363951673527246798136733732405248000000000000000000000 : Int) = (13369370361846988709616681417706479300849888730938681450721514520206308016822924050717980330623824712500331471107999557265894859076794058719308030117 : Int) * 128632420049260476688488682906527926356639015131450990737169015657351386992517536436381848483642653730273838014425840306839659479040000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))))) + ((q11EdgeS002G008082F00LogUp - q11EdgeS002G008082F00LogDown) / q11EdgeS002G008082F00LogDown)) + ((q11EdgeS002G008082F00LogK : Rat) * L2.hi)) = N3.frac (13369370361846988709616681417706479300849888730938681450721514520206308016822924050717980330623824712500331471107999557265894859076794058719308030117) (6280879885217796713305111470045308904132764410715380407088330842644110692994020333807707445490363951673527246798136733732405248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2691805665093341448559333487162275244628327604592305888752141789704618868426008714489017476638727407860083105770630028742459392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2340401096267 : Int) * 2691805665093341448559333487162275244628327604592305888752141789704618868426008714489017476638727407860083105770630028742459392000000000000000000000 ≤ (5729730155074950090210265305274323817955282644283514200865419709856800295517500680442180183105923451346103116644124049744873947827456214554795817767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1513899878632966757556385843606387443677474606237063825170751009761181282777231520083941753688042840418999320533871441171391586510652740311231496192 rfl
  have hInt114 : (5729730155074950090210265305274323817955282644283514200865419709856800295517500680442180183105923451346103116644124049744873947827456214554795817767 : Int) * 1099511627776 < ((2340401096267 : Int)+1) * 2691805665093341448559333487162275244628327604592305888752141789704618868426008714489017476638727407860083105770630028742459392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177905786460374691002947643555887800950852998355242063581390779943437585648777194405075722950684567441083785236758587571067805489347259688768503807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))))) + ((q11EdgeS002G008082F00LogK : Rat) * L2.lo))) = N3.frac (2340401096267) 1099511627776 := root129_rdn_cert (2340401096267 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6280879885217796713305111470045308904132764410715380407088330842644110692994020333807707445490363951673527246798136733732405248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2340401096269 : Int)-1) * 6280879885217796713305111470045308904132764410715380407088330842644110692994020333807707445490363951673527246798136733732405248000000000000000000000 < (13369370361846988709616681417706479300849888730938681450721514520206308016822924050717980330623824712500331471107999557265894859076794058719308030117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3231246191680984523680441796488036127217223447771937741504501263065238544704326701878525841102929096790302977429326777159549625992098074290701729791 rfl
  have hInt118 : (13369370361846988709616681417706479300849888730938681450721514520206308016822924050717980330623824712500331471107999557265894859076794058719308030117 : Int) * 1099511627776 ≤ (2340401096269 : Int) * 6280879885217796713305111470045308904132764410715380407088330842644110692994020333807707445490363951673527246798136733732405248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049633693536812189624669673557272776915540962943442665583829579578872148289693631929181604387434854883224269368809956572855622007901925709298270208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))))) + ((q11EdgeS002G008082F00LogUp - q11EdgeS002G008082F00LogDown) / q11EdgeS002G008082F00LogDown)) + ((q11EdgeS002G008082F00LogK : Rat) * L2.hi))) = N3.frac (2340401096269) 1099511627776 := root129_rup_cert (2340401096269 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G008082F00LogPositive.lo = N3.frac (2340401096267) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G008082F00LogPositive.hi = N3.frac (2340401096269) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2340401096267 : Int) * 1099511627776 = (2340401096267 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))))) + ((q11EdgeS002G008082F00LogK : Rat) * L2.lo))) = q11EdgeS002G008082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2340401096269 : Int) * 1099511627776 = (2340401096269 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F00LogY * q11EdgeS002G008082F00LogP6) / ((1 : Rat) - (q11EdgeS002G008082F00LogY ^ 2))))) + ((q11EdgeS002G008082F00LogUp - q11EdgeS002G008082F00LogDown) / q11EdgeS002G008082F00LogDown)) + ((q11EdgeS002G008082F00LogK : Rat) * L2.hi))) = q11EdgeS002G008082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G008082F00LogValue : QI := ⟨((2340401096267 : Rat) / 1099511627776), ((2340401096269 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082F00LogValue_exact : logI q11EdgeS002G008082F00LogArgument = q11EdgeS002G008082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082F00LogArgument q11EdgeS002G008082F00LogK q11EdgeS002G008082F00LogPositive q11EdgeS002G008082F00LogValue q11EdgeS002G008082F00LogK_exact q11EdgeS002G008082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F00LogArgument = N3.frac (212019940515087974912658450212648814674388201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (212019940515087974912658450212648814674388201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212019940515087974912658450212648814674388200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F00LogPositive.lo = N3.frac (2340401096267) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G008082F00LogPositive.hi = N3.frac (2340401096269) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G008082F00LogValue.lo = N3.frac (2340401096267) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G008082F00LogValue.hi = N3.frac (2340401096269) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2340401096267 : Int) * 1099511627776 = (2340401096267 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G008082F00LogPositive.lo = q11EdgeS002G008082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2340401096269 : Int) * 1099511627776 = (2340401096269 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G008082F00LogPositive.hi = q11EdgeS002G008082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082F00AtanMagnitude : Rat := ((4846694451644432596367 : Rat) / 259468804950000000000)
def q11EdgeS002G008082F00AtanReduced : Rat := ((259468804950000000000 : Rat) / 4846694451644432596367)
def q11EdgeS002G008082F00AtanRatio : Rat := ((259468804950000000000 : Rat) / 4846694451644432596367)
def q11EdgeS002G008082F00AtanDown : Rat := ((7357823227 : Rat) / 137438953472)
def q11EdgeS002G008082F00AtanUp : Rat := ((58862585817 : Rat) / 1099511627776)
def q11EdgeS002G008082F00AtanIndex : Nat := 0
theorem q11EdgeS002G008082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082F00AtanArgument = q11EdgeS002G008082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082F00AtanArgument = N3.frac (4846694451644432596367) (259468804950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt5 : (0 : Int) * 259468804950000000000 ≤ (4846694451644432596367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4846694451644432596367 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082F00AtanMagnitude = N3.frac (4846694451644432596367) (259468804950000000000) := rfl
  have hInt8 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4846694451644432596367 : Int) * 259468804950000000000 = (4846694451644432596367 : Int) * 259468804950000000000 := rfl
  have hBridge11 : q11EdgeS002G008082F00AtanArgument = q11EdgeS002G008082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082F00AtanMagnitude = q11EdgeS002G008082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G008082F00AtanMagnitude = N3.frac (4846694451644432596367) (259468804950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt5 : (1 : Int) * 259468804950000000000 < (4846694451644432596367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4587225646694432596366 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259468804950000000000 * (4846694451644432596367 : Int) = (259468804950000000000 : Int) * 1 * (4846694451644432596367 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082F00AtanMagnitude) = N3.frac (259468804950000000000) (4846694451644432596367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082F00AtanReduced = N3.frac (259468804950000000000) (4846694451644432596367) := rfl
  have hInt14 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259468804950000000000 : Int) * 4846694451644432596367 = (259468804950000000000 : Int) * 4846694451644432596367 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082F00AtanMagnitude) = q11EdgeS002G008082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082F00AtanIndex_exact : atIdx q11EdgeS002G008082F00AtanReduced = q11EdgeS002G008082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G008082F00AtanReduced = N3.frac (259468804950000000000) (4846694451644432596367) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4846694451644432596367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4846694451644432596366 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259468804950000000000 : Int) * 8 < (1 : Int) * 4846694451644432596367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2770944012044432596366 rfl
  have hBridge13 : q11EdgeS002G008082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082F00AtanIndex]
theorem q11EdgeS002G008082F00AtanRatio_exact : (q11EdgeS002G008082F00AtanReduced - (q11EdgeS002G008082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082F00AtanReduced * ((q11EdgeS002G008082F00AtanIndex : Rat) / 4)) = q11EdgeS002G008082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G008082F00AtanReduced = N3.frac (259468804950000000000) (4846694451644432596367) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259468804950000000000 : Int) * 1 - (0 : Int) * 4846694451644432596367) * (4846694451644432596367 : Int) = (259468804950000000000 : Int) * 4846694451644432596367 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082F00AtanReduced - ((q11EdgeS002G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (259468804950000000000) (4846694451644432596367) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259468804950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4846694451644432596367 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082F00AtanReduced * ((q11EdgeS002G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082F00AtanReduced * ((q11EdgeS002G008082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259468804950000000000 : Int) * 1 * (4846694451644432596367 : Int) = (259468804950000000000 : Int) * 4846694451644432596367 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F00AtanReduced - ((q11EdgeS002G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F00AtanReduced * ((q11EdgeS002G008082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259468804950000000000) (4846694451644432596367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082F00AtanRatio = N3.frac (259468804950000000000) (4846694451644432596367) := rfl
  have hInt35 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4846694451644432596367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259468804950000000000 : Int) * 4846694451644432596367 = (259468804950000000000 : Int) * 4846694451644432596367 := rfl
  have hBridge38 : ((q11EdgeS002G008082F00AtanReduced - ((q11EdgeS002G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F00AtanReduced * ((q11EdgeS002G008082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082F00AtanDown_exact : rdn q11EdgeS002G008082F00AtanRatio = q11EdgeS002G008082F00AtanDown := by
  have hBridge1 : q11EdgeS002G008082F00AtanRatio = N3.frac (259468804950000000000) (4846694451644432596367) := rfl
  have hInt2 : 0 < (4846694451644432596367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58862585816 : Int) * 4846694451644432596367 ≤ (259468804950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3816470268919772669528 rfl
  have hInt4 : (259468804950000000000 : Int) * 1099511627776 < ((58862585816 : Int)+1) * 4846694451644432596367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030224182724659926838 rfl
  have hBridge5 : (rdn q11EdgeS002G008082F00AtanRatio) = N3.frac (58862585816) 1099511627776 := root129_rdn_cert (58862585816 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58862585816 : Int) * 137438953472 = (7357823227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082F00AtanRatio) = q11EdgeS002G008082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082F00AtanUp_exact : rup q11EdgeS002G008082F00AtanRatio = q11EdgeS002G008082F00AtanUp := by
  have hBridge1 : q11EdgeS002G008082F00AtanRatio = N3.frac (259468804950000000000) (4846694451644432596367) := rfl
  have hInt2 : 0 < (4846694451644432596367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58862585817 : Int)-1) * 4846694451644432596367 < (259468804950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3816470268919772669527 rfl
  have hInt4 : (259468804950000000000 : Int) * 1099511627776 ≤ (58862585817 : Int) * 4846694451644432596367 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1030224182724659926839 rfl
  have hBridge5 : (rup q11EdgeS002G008082F00AtanRatio) = N3.frac (58862585817) 1099511627776 := root129_rup_cert (58862585817 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F00AtanUp = N3.frac (58862585817) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58862585817 : Int) * 1099511627776 = (58862585817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082F00AtanRatio) = q11EdgeS002G008082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082F00AtanH0 : Rat := ((8325057662848314995779618824925245681507578652349491517129898619977899744196554604653349984904742182502507317423517 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G008082F00AtanH1 : Rat := ((146796184737165393782708005264978005651516566527213857459432044544751514905805045735138939867 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G008082F00AtanH2 : Rat := ((4661270145451505987883803509810513240573589629254217960517664042377197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G008082F00AtanH3 : Rat := ((35245822556968385627599280044686375358361890255 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G008082F00AtanH4 : Rat := ((207296887182506363160863 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G008082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F00AtanP1 : Rat := ((54137562639780693529 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G008082F00AtanP2 : Rat := ((2930875688576178333977808408448222473841 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G008082F00AtanP3 : Rat := ((158670466179703226963333106397193016819851992643279040474889 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G008082F00AtanP4 : Rat := ((8590032301886887486347787464231181038293874922429732845459483096312145929293281 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G008082F00AtanP5 : Rat := ((465043411821140911816882668734417328954376313299694457349374742252809445628599641230431515019878649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G008082F00AtanP6 : Rat := ((25176316837684345560244907591575604933867826262740243388336837116725774689921989023237738254628669172069880278639562321 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G008082F00AtanH6_exact : hsum (-q11EdgeS002G008082F00AtanDown ^ 2) 6 0 = q11EdgeS002G008082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge8 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (-54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082F00AtanH5_exact : hsum (-q11EdgeS002G008082F00AtanDown ^ 2) 5 1 = q11EdgeS002G008082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge8 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (-54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-54137562639780693529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH6)) = q11EdgeS002G008082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F00AtanDown ^ 2) 5 0 q11EdgeS002G008082F00AtanH6 q11EdgeS002G008082F00AtanH5 q11EdgeS002G008082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d4cddbdc0730283 : q11EdgeS002G008082F00AtanH4 = N3.frac (207296887182506363160863) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanH4_exact : hsum (-q11EdgeS002G008082F00AtanDown ^ 2) 4 2 = q11EdgeS002G008082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge8 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (-54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F00AtanH4 = N3.frac (207296887182506363160863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5d4cddbdc0730283
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54137562639780693529 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-54137562639780693529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH5) = N3.frac (-54137562639780693529) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-54137562639780693529 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207296887182506363160863 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH5)) = N3.frac (207296887182506363160863) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207296887182506363160863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207296887182506363160863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH5)) = q11EdgeS002G008082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F00AtanDown ^ 2) 4 1 q11EdgeS002G008082F00AtanH5 q11EdgeS002G008082F00AtanH4 q11EdgeS002G008082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_353feb4bef8d1113 : q11EdgeS002G008082F00AtanH3 = N3.frac (35245822556968385627599280044686375358361890255) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanH3_exact : hsum (-q11EdgeS002G008082F00AtanDown ^ 2) 3 3 = q11EdgeS002G008082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge8 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (-54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F00AtanH3 = N3.frac (35245822556968385627599280044686375358361890255) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_353feb4bef8d1113
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F00AtanH4 = N3.frac (207296887182506363160863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5d4cddbdc0730283
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-54137562639780693529 : Int) * (207296887182506363160863 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-11222548214874489799042528455518466730155527 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH4) = N3.frac (-11222548214874489799042528455518466730155527) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-11222548214874489799042528455518466730155527 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35245822556968385627599280044686375358361890255 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH4)) = N3.frac (35245822556968385627599280044686375358361890255) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35245822556968385627599280044686375358361890255 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35245822556968385627599280044686375358361890255 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH4)) = q11EdgeS002G008082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F00AtanDown ^ 2) 3 2 q11EdgeS002G008082F00AtanH4 q11EdgeS002G008082F00AtanH3 q11EdgeS002G008082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d6852cabbb6e0f46 : q11EdgeS002G008082F00AtanH2 = N3.frac (4661270145451505987883803509810513240573589629254217960517664042377197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanH2_exact : hsum (-q11EdgeS002G008082F00AtanDown ^ 2) 2 4 = q11EdgeS002G008082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge8 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (-54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F00AtanH2 = N3.frac (4661270145451505987883803509810513240573589629254217960517664042377197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d6852cabbb6e0f46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F00AtanH3 = N3.frac (35245822556968385627599280044686375358361890255) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_353feb4bef8d1113
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-54137562639780693529 : Int) * (35245822556968385627599280044686375358361890255 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1908122926468471308451370803127554726809128390187244366707286659895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH3) = N3.frac (-1908122926468471308451370803127554726809128390187244366707286659895) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1908122926468471308451370803127554726809128390187244366707286659895 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4661270145451505987883803509810513240573589629254217960517664042377197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH3)) = N3.frac (4661270145451505987883803509810513240573589629254217960517664042377197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4661270145451505987883803509810513240573589629254217960517664042377197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4661270145451505987883803509810513240573589629254217960517664042377197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH3)) = q11EdgeS002G008082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F00AtanDown ^ 2) 2 3 q11EdgeS002G008082F00AtanH3 q11EdgeS002G008082F00AtanH2 q11EdgeS002G008082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c6f41424918b352f : q11EdgeS002G008082F00AtanH1 = N3.frac (146796184737165393782708005264978005651516566527213857459432044544751514905805045735138939867) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanH1_exact : hsum (-q11EdgeS002G008082F00AtanDown ^ 2) 1 5 = q11EdgeS002G008082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge8 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (-54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F00AtanH1 = N3.frac (146796184737165393782708005264978005651516566527213857459432044544751514905805045735138939867) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c6f41424918b352f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F00AtanH2 = N3.frac (4661270145451505987883803509810513240573589629254217960517664042377197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d6852cabbb6e0f46
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-54137562639780693529 : Int) * (4661270145451505987883803509810513240573589629254217960517664042377197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-252349804480320569795417867073980349386308140545915633364344143017885170860822742475058213 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH2) = N3.frac (-252349804480320569795417867073980349386308140545915633364344143017885170860822742475058213) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-252349804480320569795417867073980349386308140545915633364344143017885170860822742475058213 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146796184737165393782708005264978005651516566527213857459432044544751514905805045735138939867 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH2)) = N3.frac (146796184737165393782708005264978005651516566527213857459432044544751514905805045735138939867) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146796184737165393782708005264978005651516566527213857459432044544751514905805045735138939867 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146796184737165393782708005264978005651516566527213857459432044544751514905805045735138939867 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH2)) = q11EdgeS002G008082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F00AtanDown ^ 2) 1 4 q11EdgeS002G008082F00AtanH2 q11EdgeS002G008082F00AtanH1 q11EdgeS002G008082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5291f179c0f02e0e : q11EdgeS002G008082F00AtanH0 = N3.frac (8325057662848314995779618824925245681507578652349491517129898619977899744196554604653349984904742182502507317423517) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanH0_exact : hsum (-q11EdgeS002G008082F00AtanDown ^ 2) 0 6 = q11EdgeS002G008082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge8 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (-54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F00AtanH0 = N3.frac (8325057662848314995779618824925245681507578652349491517129898619977899744196554604653349984904742182502507317423517) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5291f179c0f02e0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F00AtanH1 = N3.frac (146796184737165393782708005264978005651516566527213857459432044544751514905805045735138939867) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c6f41424918b352f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-54137562639780693529 : Int) * (146796184737165393782708005264978005651516566527213857459432044544751514905805045735138939867 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-7947187646489110088720649378808385545723140385052715318882913573823030354094490106808253204158738847283087020643 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH1) = N3.frac (-7947187646489110088720649378808385545723140385052715318882913573823030354094490106808253204158738847283087020643) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-7947187646489110088720649378808385545723140385052715318882913573823030354094490106808253204158738847283087020643 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8325057662848314995779618824925245681507578652349491517129898619977899744196554604653349984904742182502507317423517 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH1)) = N3.frac (8325057662848314995779618824925245681507578652349491517129898619977899744196554604653349984904742182502507317423517) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8325057662848314995779618824925245681507578652349491517129898619977899744196554604653349984904742182502507317423517 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8325057662848314995779618824925245681507578652349491517129898619977899744196554604653349984904742182502507317423517 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F00AtanDown ^ 2)) * q11EdgeS002G008082F00AtanH1)) = q11EdgeS002G008082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F00AtanDown ^ 2) 0 5 q11EdgeS002G008082F00AtanH1 q11EdgeS002G008082F00AtanH0 q11EdgeS002G008082F00AtanH1_exact hBridge33
theorem q11EdgeS002G008082F00AtanP0_exact : (q11EdgeS002G008082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ddad111c0b8cbf34 : q11EdgeS002G008082F00AtanP1 = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanP1_exact : (q11EdgeS002G008082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G008082F00AtanP1 = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ddad111c0b8cbf34
  have hBridge2 : q11EdgeS002G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge10 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (54137562639780693529 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F00AtanP0 * (q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54137562639780693529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (54137562639780693529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F00AtanP0 * (q11EdgeS002G008082F00AtanDown ^ 2)) = q11EdgeS002G008082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00AtanDown ^ 2) 0 q11EdgeS002G008082F00AtanP0 q11EdgeS002G008082F00AtanP1 q11EdgeS002G008082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2bbda19809e0008f : q11EdgeS002G008082F00AtanP2 = N3.frac (2930875688576178333977808408448222473841) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanP2_exact : (q11EdgeS002G008082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G008082F00AtanP2 = N3.frac (2930875688576178333977808408448222473841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2bbda19809e0008f
  have hBridge2 : q11EdgeS002G008082F00AtanP1 = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ddad111c0b8cbf34
  have hBridge3 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge10 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54137562639780693529 : Int) * (54137562639780693529 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2930875688576178333977808408448222473841 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F00AtanP1 * (q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (2930875688576178333977808408448222473841) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2930875688576178333977808408448222473841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2930875688576178333977808408448222473841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F00AtanP1 * (q11EdgeS002G008082F00AtanDown ^ 2)) = q11EdgeS002G008082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00AtanDown ^ 2) 1 q11EdgeS002G008082F00AtanP1 q11EdgeS002G008082F00AtanP2 q11EdgeS002G008082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0bce7aceb9027122 : q11EdgeS002G008082F00AtanP3 = N3.frac (158670466179703226963333106397193016819851992643279040474889) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanP3_exact : (q11EdgeS002G008082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G008082F00AtanP3 = N3.frac (158670466179703226963333106397193016819851992643279040474889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0bce7aceb9027122
  have hBridge2 : q11EdgeS002G008082F00AtanP2 = N3.frac (2930875688576178333977808408448222473841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2bbda19809e0008f
  have hBridge3 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge10 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2930875688576178333977808408448222473841 : Int) * (54137562639780693529 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (158670466179703226963333106397193016819851992643279040474889 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F00AtanP2 * (q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (158670466179703226963333106397193016819851992643279040474889) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158670466179703226963333106397193016819851992643279040474889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (158670466179703226963333106397193016819851992643279040474889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F00AtanP2 * (q11EdgeS002G008082F00AtanDown ^ 2)) = q11EdgeS002G008082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00AtanDown ^ 2) 2 q11EdgeS002G008082F00AtanP2 q11EdgeS002G008082F00AtanP3 q11EdgeS002G008082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2bc144216f9aa1b : q11EdgeS002G008082F00AtanP4 = N3.frac (8590032301886887486347787464231181038293874922429732845459483096312145929293281) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanP4_exact : (q11EdgeS002G008082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G008082F00AtanP4 = N3.frac (8590032301886887486347787464231181038293874922429732845459483096312145929293281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a2bc144216f9aa1b
  have hBridge2 : q11EdgeS002G008082F00AtanP3 = N3.frac (158670466179703226963333106397193016819851992643279040474889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0bce7aceb9027122
  have hBridge3 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge10 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158670466179703226963333106397193016819851992643279040474889 : Int) * (54137562639780693529 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (8590032301886887486347787464231181038293874922429732845459483096312145929293281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F00AtanP3 * (q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (8590032301886887486347787464231181038293874922429732845459483096312145929293281) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8590032301886887486347787464231181038293874922429732845459483096312145929293281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (8590032301886887486347787464231181038293874922429732845459483096312145929293281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F00AtanP3 * (q11EdgeS002G008082F00AtanDown ^ 2)) = q11EdgeS002G008082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00AtanDown ^ 2) 3 q11EdgeS002G008082F00AtanP3 q11EdgeS002G008082F00AtanP4 q11EdgeS002G008082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7b80b178802d102d : q11EdgeS002G008082F00AtanP5 = N3.frac (465043411821140911816882668734417328954376313299694457349374742252809445628599641230431515019878649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanP5_exact : (q11EdgeS002G008082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G008082F00AtanP5 = N3.frac (465043411821140911816882668734417328954376313299694457349374742252809445628599641230431515019878649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7b80b178802d102d
  have hBridge2 : q11EdgeS002G008082F00AtanP4 = N3.frac (8590032301886887486347787464231181038293874922429732845459483096312145929293281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a2bc144216f9aa1b
  have hBridge3 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge10 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8590032301886887486347787464231181038293874922429732845459483096312145929293281 : Int) * (54137562639780693529 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (465043411821140911816882668734417328954376313299694457349374742252809445628599641230431515019878649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F00AtanP4 * (q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (465043411821140911816882668734417328954376313299694457349374742252809445628599641230431515019878649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (465043411821140911816882668734417328954376313299694457349374742252809445628599641230431515019878649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (465043411821140911816882668734417328954376313299694457349374742252809445628599641230431515019878649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F00AtanP4 * (q11EdgeS002G008082F00AtanDown ^ 2)) = q11EdgeS002G008082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00AtanDown ^ 2) 4 q11EdgeS002G008082F00AtanP4 q11EdgeS002G008082F00AtanP5 q11EdgeS002G008082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_138da31dd5362895 : q11EdgeS002G008082F00AtanP6 = N3.frac (25176316837684345560244907591575604933867826262740243388336837116725774689921989023237738254628669172069880278639562321) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanP6_exact : (q11EdgeS002G008082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G008082F00AtanP6 = N3.frac (25176316837684345560244907591575604933867826262740243388336837116725774689921989023237738254628669172069880278639562321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_138da31dd5362895
  have hBridge2 : q11EdgeS002G008082F00AtanP5 = N3.frac (465043411821140911816882668734417328954376313299694457349374742252809445628599641230431515019878649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7b80b178802d102d
  have hBridge3 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7357823227 : Int) * (7357823227 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54137562639780693529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F00AtanDown ^ 2) = (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanDown) := pow_two q11EdgeS002G008082F00AtanDown
  have hBridge10 : (q11EdgeS002G008082F00AtanDown ^ 2) = N3.frac (54137562639780693529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (465043411821140911816882668734417328954376313299694457349374742252809445628599641230431515019878649 : Int) * (54137562639780693529 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (25176316837684345560244907591575604933867826262740243388336837116725774689921989023237738254628669172069880278639562321 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F00AtanP5 * (q11EdgeS002G008082F00AtanDown ^ 2)) = N3.frac (25176316837684345560244907591575604933867826262740243388336837116725774689921989023237738254628669172069880278639562321) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25176316837684345560244907591575604933867826262740243388336837116725774689921989023237738254628669172069880278639562321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (25176316837684345560244907591575604933867826262740243388336837116725774689921989023237738254628669172069880278639562321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F00AtanP5 * (q11EdgeS002G008082F00AtanDown ^ 2)) = q11EdgeS002G008082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F00AtanDown ^ 2) 5 q11EdgeS002G008082F00AtanP5 q11EdgeS002G008082F00AtanP6 q11EdgeS002G008082F00AtanP5_exact hBridge19
def q11EdgeS002G008082F00AtanSeries : QI := ⟨((15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Rat) / (45045 * 2 ^ 481)), ((15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G008082F00AtanShifted : QI := ⟨((15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Rat) / (45045 * 2 ^ 481)), ((15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G008082F00AtanPositive : QI := ⟨((8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G008082F00AtanValue : QI := ⟨((104268898601 : Rat) / 68719476736), ((834151188809 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4a7f66a69d5f6ead : q11EdgeS002G008082F00AtanSeries.lo = N3.frac (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02984063c3b64851 : q11EdgeS002G008082F00AtanSeries.hi = N3.frac (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanSeries_exact : atser q11EdgeS002G008082F00AtanRatio = q11EdgeS002G008082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082F00AtanRatio q11EdgeS002G008082F00AtanDown q11EdgeS002G008082F00AtanUp q11EdgeS002G008082F00AtanH0 q11EdgeS002G008082F00AtanP6 q11EdgeS002G008082F00AtanSeries
    q11EdgeS002G008082F00AtanDown_exact q11EdgeS002G008082F00AtanUp_exact q11EdgeS002G008082F00AtanH0_exact q11EdgeS002G008082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F00AtanDown = N3.frac (7357823227) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G008082F00AtanUp = N3.frac (58862585817) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082F00AtanH0 = N3.frac (8325057662848314995779618824925245681507578652349491517129898619977899744196554604653349984904742182502507317423517) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5291f179c0f02e0e
  have hBridge7 : q11EdgeS002G008082F00AtanP6 = N3.frac (25176316837684345560244907591575604933867826262740243388336837116725774689921989023237738254628669172069880278639562321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_138da31dd5362895
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (7357823227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7357823227 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7357823227 : Int) * (8325057662848314995779618824925245681507578652349491517129898619977899744196554604653349984904742182502507317423517 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (61254302637819667053759686363241419214077906584786446806377836442228636964526767923492220802292211412863621325876215178629359 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanH0) = N3.frac (61254302637819667053759686363241419214077906584786446806377836442228636964526767923492220802292211412863621325876215178629359) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7357823227 : Int) * (25176316837684345560244907591575604933867826262740243388336837116725774689921989023237738254628669172069880278639562321 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (185242888798625066657464308885763615508988491023990767470337961037160615203076733653217673272853262294354624781283403606567829867 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanP6) = N3.frac (185242888798625066657464308885763615508988491023990767470337961037160615203076733653217673272853262294354624781283403606567829867) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (185242888798625066657464308885763615508988491023990767470337961037160615203076733653217673272853262294354624781283403606567829867 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (185242888798625066657464308885763615508988491023990767470337961037160615203076733653217673272853262294354624781283403606567829867 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanP6) / (13 : Rat)) = N3.frac (185242888798625066657464308885763615508988491023990767470337961037160615203076733653217673272853262294354624781283403606567829867) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((61254302637819667053759686363241419214077906584786446806377836442228636964526767923492220802292211412863621325876215178629359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (185242888798625066657464308885763615508988491023990767470337961037160615203076733653217673272853262294354624781283403606567829867 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanH0) - ((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanP6) / (13 : Rat))) = N3.frac (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((61254302637819667053759686363241419214077906584786446806377836442228636964526767923492220802292211412863621325876215178629359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (185242888798625066657464308885763615508988491023990767470337961037160615203076733653217673272853262294354624781283403606567829867 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (15041793816836451844708319629412128711303522392759088605076467231459622299019104535391884346535806989565576789292744308313673392749801474194124534083 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanH0) + ((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanP6) / (13 : Rat))) = N3.frac (15041793816836451844708319629412128711303522392759088605076467231459622299019104535391884346535806989565576789292744308313673392749801474194124534083) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58862585817 : Int) * 137438953472 - (7357823227 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G008082F00AtanUp - q11EdgeS002G008082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15041793816836451844708319629412128711303522392759088605076467231459622299019104535391884346535806989565576789292744308313673392749801474194124534083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanH0) + ((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F00AtanUp - q11EdgeS002G008082F00AtanDown)) = N3.frac (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082F00AtanSeries.lo = N3.frac (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a7f66a69d5f6ead
  have hBridge52 : q11EdgeS002G008082F00AtanSeries.hi = N3.frac (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_02984063c3b64851
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanH0) - ((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanP6) / (13 : Rat))) = q11EdgeS002G008082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanH0) + ((q11EdgeS002G008082F00AtanDown * q11EdgeS002G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F00AtanUp - q11EdgeS002G008082F00AtanDown)) = q11EdgeS002G008082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_685b3bfedac0e860 : q11EdgeS002G008082F00AtanShifted.lo = N3.frac (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00df6b2db2dd8b8d : q11EdgeS002G008082F00AtanShifted.hi = N3.frac (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanShifted_exact : atanS q11EdgeS002G008082F00AtanReduced = q11EdgeS002G008082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082F00AtanReduced q11EdgeS002G008082F00AtanRatio q11EdgeS002G008082F00AtanIndex q11EdgeS002G008082F00AtanSeries q11EdgeS002G008082F00AtanShifted
    q11EdgeS002G008082F00AtanIndex_exact q11EdgeS002G008082F00AtanRatio_exact q11EdgeS002G008082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F00AtanSeries.lo = N3.frac (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a7f66a69d5f6ead
  have hBridge5 : q11EdgeS002G008082F00AtanSeries.hi = N3.frac (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_02984063c3b64851
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082F00AtanSeries.lo) = N3.frac (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082F00AtanSeries.hi) = N3.frac (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082F00AtanShifted.lo = N3.frac (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_685b3bfedac0e860
  have hBridge17 : q11EdgeS002G008082F00AtanShifted.hi = N3.frac (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00df6b2db2dd8b8d
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082F00AtanSeries.lo) = q11EdgeS002G008082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082F00AtanSeries.hi) = q11EdgeS002G008082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5a66e36b3dd3fed4 : q11EdgeS002G008082F00AtanPositive.lo = N3.frac (8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d12e0f9e1a25bff8 : q11EdgeS002G008082F00AtanPositive.hi = N3.frac (8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F00AtanPositive_exact : atanP q11EdgeS002G008082F00AtanMagnitude = q11EdgeS002G008082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082F00AtanMagnitude q11EdgeS002G008082F00AtanReduced q11EdgeS002G008082F00AtanShifted q11EdgeS002G008082F00AtanPositive
    q11EdgeS002G008082F00AtanReduced_exact q11EdgeS002G008082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F00AtanMagnitude = N3.frac (4846694451644432596367) (259468804950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt7 : (1 : Int) * 259468804950000000000 < (4846694451644432596367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4587225646694432596366 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082F00AtanShifted.lo = N3.frac (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_685b3bfedac0e860
  have hBridge24 : q11EdgeS002G008082F00AtanShifted.hi = N3.frac (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00df6b2db2dd8b8d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (15041793817092236612957504101168334109165359613461899347983969122282901408566697478618978170412590394873400850313717337889878548882739490837569433923 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F00AtanShifted.hi) = N3.frac (8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (15041793816836450560975100254940416775075861814417233127786224435203603729577034547868820989214042772767101008419636608436123658455814480679063555773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F00AtanShifted.lo) = N3.frac (8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082F00AtanPositive.lo = N3.frac (8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a66e36b3dd3fed4
  have hBridge46 : q11EdgeS002G008082F00AtanPositive.hi = N3.frac (8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d12e0f9e1a25bff8
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F00AtanShifted.hi) = q11EdgeS002G008082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F00AtanShifted.lo) = q11EdgeS002G008082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082F00AtanValue_exact : atanI q11EdgeS002G008082F00AtanArgument = q11EdgeS002G008082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082F00AtanArgument q11EdgeS002G008082F00AtanMagnitude q11EdgeS002G008082F00AtanPositive q11EdgeS002G008082F00AtanValue
    q11EdgeS002G008082F00AtanMagnitude_exact q11EdgeS002G008082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F00AtanArgument = N3.frac (4846694451644432596367) (259468804950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt7 : (0 : Int) * 259468804950000000000 ≤ (4846694451644432596367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4846694451644432596367 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F00AtanPositive.lo = N3.frac (8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a66e36b3dd3fed4
  have hBridge10 : q11EdgeS002G008082F00AtanPositive.hi = N3.frac (8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d12e0f9e1a25bff8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1668302377616 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2220085108507603229172958093516952658546223320149227180405683316769411194346902230629496664534491849615786823214294148503817807181475699212515897393967892858404864 rfl
  have hInt13 : (8139158955157811387849339457478368458973572708720768907133679169912019050685645191639773571295867343794066352528507294062535347983091459605886124933514206256762889 : Int) * 1099511627776 < ((1668302377616 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3144110274525533903951738531850523852167186230950306873032530994690125166398960438678944055546646602566769486003683807441214467616861886680040902606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G008082F00AtanPositive.lo) = N3.frac (1668302377616) 1099511627776 := root129_rdn_cert (1668302377616 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1668302377618 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2220112059834463991830296505302887009173853061570827979746672554650142714264645261779734437351442919475852965122664089550040601144485571282128603411404597911093247 rfl
  have hInt17 : (8139158955162690119641571884707634740763644926112832009524391921690483061570772644169936494745381943511959795178711584221049350431184161011254174913577366354194423 : Int) * 1099511627776 ≤ (1668302377618 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3144083323198673141294400120064589501539556489528706073691541756809393646481217407528706282729695532706703344095313866394991673653852014610428196588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G008082F00AtanPositive.hi) = N3.frac (1668302377618) 1099511627776 := root129_rup_cert (1668302377618 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082F00AtanValue.lo = N3.frac (104268898601) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G008082F00AtanValue.hi = N3.frac (834151188809) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668302377616 : Int) * 68719476736 = (104268898601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082F00AtanPositive.lo) = q11EdgeS002G008082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668302377618 : Int) * 549755813888 = (834151188809 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082F00AtanPositive.hi) = q11EdgeS002G008082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082F00 : EV := ⟨⟨((231573742111 : Rat) / 549755813888), ((231573742113 : Rat) / 549755813888)⟩, ⟨((2340401096267 : Rat) / 2199023255552), ((2340401096269 : Rat) / 2199023255552)⟩, ⟨((104268898601 : Rat) / 68719476736), ((834151188809 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G008082F00AtU_exact : edge q11EdgeS002G008082F00U q11EdgeS002G008082Y = q11EdgeS002G008082F00 := by
  refine q11Edge082_exact q11EdgeS002G008082F00U q11EdgeS002G008082Y q11EdgeS002G008082F00LogArgument q11EdgeS002G008082F00AtanArgument q11EdgeS002G008082F00LogValue q11EdgeS002G008082F00AtanValue q11EdgeS002G008082F00
    q11EdgeS002G008082F00LogArgument_exact q11EdgeS002G008082F00AtanArgument_exact q11EdgeS002G008082F00LogValue_exact q11EdgeS002G008082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F00U = N3.frac (14540083354933297789101) (5023108504669233245000) := rfl
  have hBridge5 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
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
  have hInt17 : 0 < (5023108504669233245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5023108504669233244999 rfl
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (14540083354933297789101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14540083354933297789101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082F00LogValue.lo = N3.frac (2340401096267) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G008082F00LogValue.hi = N3.frac (2340401096269) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2340401096267 : Int) * (2199023255552 : Int) = (2340401096267 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.lo) = N3.frac (2340401096267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2340401096269 : Int) * (2199023255552 : Int) = (2340401096269 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.hi) = N3.frac (2340401096269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082F00AtanValue.lo = N3.frac (104268898601) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G008082F00AtanValue.hi = N3.frac (834151188809) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2340401096267 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (141377840715 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.lo) - (1 : Rat)) = N3.frac (141377840715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14540083354933297789101 : Int) * (141377840715 : Int) * (2209186483385735176670305845248000 : Int) = (411129117707316516855436568209443 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.lo) - (1 : Rat))) = N3.frac (411129117707316516855436568209443) (2209186483385735176670305845248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539352168795345502116773888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (104268898601 : Int) * (539352168795345502116773888 : Int) = (126818093031816547851328125 : Int) * 1004621700933846649 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082F00AtanValue.lo) = N3.frac (126818093031816547851328125) (539352168795345502116773888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539352168795345502116773888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((411129117707316516855436568209443 : Int) * 539352168795345502116773888 + (126818093031816547851328125 : Int) * 2209186483385735176670305845248000) * (2209186483385735176670305845248000 : Int) = (930576026765637096854476568209443 : Int) * 2209186483385735176670305845248000 * 539352168795345502116773888 := rfl
  have hBridge57 : ((q11EdgeS002G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F00AtanValue.lo)) = N3.frac (930576026765637096854476568209443) (2209186483385735176670305845248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2340401096269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (141377840717 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.hi) - (1 : Rat)) = N3.frac (141377840717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14540083354933297789101 : Int) * (141377840717 : Int) * (11045932416928675883351529226240000 : Int) = (2055645588565662750987049436625417 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.hi) - (1 : Rat))) = N3.frac (2055645588565662750987049436625417) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (834151188809 : Int) * (4314817350362764016934191104 : Int) = (1014544744255748642833828125 : Int) * 1004621700933846649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082F00AtanValue.hi) = N3.frac (1014544744255748642833828125) (4314817350362764016934191104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2055645588565662750987049436625417 : Int) * 4314817350362764016934191104 + (1014544744255748642833828125 : Int) * 11045932416928675883351529226240000) * (11045932416928675883351529226240000 : Int) = (4652880133860379276641649436625417 : Int) * 11045932416928675883351529226240000 * 4314817350362764016934191104 := rfl
  have hBridge77 : ((q11EdgeS002G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F00AtanValue.hi)) = N3.frac (4652880133860379276641649436625417) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2209186483385735176670305845248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (463147484222 : Int) * 2209186483385735176670305845248000 ≤ (930576026765637096854476568209443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1057740947375641946502512947232768 rfl
  have hInt80 : (930576026765637096854476568209443 : Int) * 1099511627776 < ((463147484222 : Int)+1) * 2209186483385735176670305845248000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151445536010093230167792898015231 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F00AtanValue.lo))) = N3.frac (463147484222) 1099511627776 := root129_rdn_cert (463147484222 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11045932416928675883351529226240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((463147484226 : Int)-1) * 11045932416928675883351529226240000 < (4652880133860379276641649436625417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548356538307064261948741980782591 rfl
  have hInt84 : (4652880133860379276641649436625417 : Int) * 1099511627776 ≤ (463147484226 : Int) * 11045932416928675883351529226240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3497575878621611621402787245457408 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F00AtanValue.hi))) = N3.frac (463147484226) 1099511627776 := root129_rup_cert (463147484226 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082F00.g.lo = N3.frac (231573742111) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (463147484222 : Int) * 549755813888 = (231573742111 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F00AtanValue.lo))) = q11EdgeS002G008082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082F00.g.hi = N3.frac (231573742113) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (463147484226 : Int) * 549755813888 = (231573742113 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F00AtanValue.hi))) = q11EdgeS002G008082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082F00.l.lo = N3.frac (2340401096267) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2340401096267 : Int) * 2199023255552 = (2340401096267 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.lo) = q11EdgeS002G008082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082F00.l.hi = N3.frac (2340401096269) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2340401096269 : Int) * 2199023255552 = (2340401096269 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F00LogValue.hi) = q11EdgeS002G008082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082F00.a.lo = N3.frac (104268898601) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104268898601 : Int) * 68719476736 = (104268898601 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G008082F00AtanValue.lo = q11EdgeS002G008082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082F00.a.hi = N3.frac (834151188809) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834151188809 : Int) * 549755813888 = (834151188809 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G008082F00AtanValue.hi = q11EdgeS002G008082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082F00_exact : edge (q11EdgeS002G008082X + frequencyEdge 0) q11EdgeS002G008082Y = q11EdgeS002G008082F00 := by
  rw [q11EdgeS002G008082F00U_exact]
  exact q11EdgeS002G008082F00AtU_exact

end Li2Lean.P0.Q11Data
end
